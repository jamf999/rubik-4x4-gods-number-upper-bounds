// m12_canon.h -- canonical form of a merged state under the 192 symmetries, packed keys, and a concurrent hash set.
#pragma once
#include "m12_common.h"

static const u64 NW12 = 2704156, NB = 12870, NA1 = 70;
static vector<u32> U8, U12, U4of8, U8of16;  // unranking tables
static void initUnrank() {
  U8.assign(BINOM[24][8], 0);
  U12.assign(BINOM[24][12], 0);
  U4of8.assign(70, 0);
  U8of16.assign(12870, 0);
  for (u32 m = 0; m < (1u << 24); m++) {
    int c = __builtin_popcount(m);
    if (c == 8) U8[rankSet(m)] = m;
    if (c == 12) U12[rankSet(m)] = m;
    if (c == 4 && m < 256) U4of8[rankSet(m)] = m;
    if (c == 8 && m < 65536) U8of16[rankSet(m)] = m;
  }
}
static inline u64 centreKey(const St& s) {
  return ((u64)rankSet(s.a) * NA1 + rankSet(pext24(s.a1, s.a))) * NB + rankSet(pext24(s.b, ALL ^ s.a));
}
static inline St unkeyCentre(u64 ck, St s) {
  u32 rB = ck % NB;
  ck /= NB;
  u32 rA1 = ck % NA1, rA = ck / NA1;
  s.a = U8[rA];
  s.a1 = pdep24(U4of8[rA1], s.a);
  s.b = pdep24(U8of16[rB], ALL ^ s.a);
  return s;
}
static inline u64 plainKey(const St& s) { return ((centreKey(s) * NW12 + rankSet(s.w)) << 1) | s.par; }
static inline St unkey(u64 k) {
  St s;
  s.par = k & 1;
  k >>= 1;
  s.w = U12[k % NW12];
  return unkeyCentre(k / NW12, s);
}

struct Canon {
  vector<Sym> Y;
  vector<u32> wc;        // canonical wing rank of every wing rank
  vector<u8> we;         // a group element taking it there
  vector<int> off;       // canonical wing rank -> offset into lst (-1 if not canonical)
  vector<u8> lst, len_;  // stabilizer lists of the canonical wing sets
  void init() {
    Y = symmetryGroup(false);
    CHECK(Y.size() == 192, "group order %zu", Y.size());
    wc.assign(NW12, 0);
    we.assign(NW12, 0);
    off.assign(NW12, -1);
    len_.assign(NW12, 0);
    par(NW12, 4096, [&](size_t a, size_t b, int) {
      for (size_t r = a; r < b; r++) {
        u32 w = U12[r], best = ~0u;
        int e = -1;
        for (size_t k = 0; k < Y.size(); k++) {
          u32 t = SW[Y[k].g](w) ^ (Y[k].lc ? ALL : 0), q = rankSet(t);
          if (q < best) {
            best = q;
            e = k;
          }
        }
        wc[r] = best;
        we[r] = e;
      }
    });
    for (u32 r = 0; r < NW12; r++)
      if (wc[r] == r) {
        off[r] = lst.size();
        u32 w = U12[r];
        int n = 0;
        for (size_t k = 0; k < Y.size(); k++)
          if ((SW[Y[k].g](w) ^ (Y[k].lc ? ALL : 0)) == w) {
            lst.push_back(k);
            n++;
          }
        len_[r] = n;
      }
  }
  // canonical key; *stab = order of the stabilizer of the state in the group of 192
  inline u64 key(const St& s, int* stab = nullptr) const {
    u32 rw = rankSet(s.w), cw = wc[rw];
    St s0 = applySym(Y[we[rw]], s);
    const u8* L = &lst[off[cw]];
    u64 best = ~0ull;
    int n = 0;
    for (int i = 0, e = len_[cw]; i < e; i++) {
      u64 ck = centreKey(applySym(Y[L[i]], s0));
      if (ck < best) {
        best = ck;
        n = 1;
      } else if (ck == best)
        n++;
    }
    if (stab) *stab = n;
    return ((best * NW12 + cw) << 1) | s.par;
  }
};

struct HashSet {
  atomic<u64>* t;
  u8* d;  // value per slot (distance)
  u64 m;
  size_t slots;
  HashSet(int bits) : m((1ull << bits) - 1), slots(1ull << bits) {
    t = new atomic<u64>[slots];
    d = new u8[slots];
    for (size_t i = 0; i < slots; i++) t[i].store(~0ull, memory_order_relaxed);
    memset(d, 255, slots);
  }
  ~HashSet() {
    delete[] t;
    delete[] d;
  }
  static inline u64 h(u64 k) {
    k ^= k >> 31;
    k *= 0x9E3779B97F4A7C15ull;
    k ^= k >> 29;
    k *= 0xD6E8FEB86659FD93ull;
    return k ^ k >> 32;
  }
  atomic<u64> used{0};
  // returns true if newly inserted (and stores val); dies instead of looping when the table is nearly full
  inline bool add(u64 k, u8 val) {
    for (u64 i = h(k) & m;; i = (i + 1) & m) {
      u64 v = t[i].load(memory_order_relaxed);
      if (v == k) return false;
      if (v == ~0ull) {
        if (t[i].compare_exchange_strong(v, k)) {
          d[i] = val;
          if (used.fetch_add(1, memory_order_relaxed) > slots / 10 * 9) die("hash set over 90%% full (%zu slots)", slots);
          return true;
        }
        if (v == k) return false;
      }
    }
  }
  inline void prefetch(u64 k) const {
    u64 i = h(k) & m;
    __builtin_prefetch(&t[i]);
    __builtin_prefetch(&d[i]);
  }
  inline int get(u64 k) const {  // 255 if absent
    for (u64 i = h(k) & m;; i = (i + 1) & m) {
      u64 v = t[i].load(memory_order_relaxed);
      if (v == k) return d[i];
      if (v == ~0ull) return 255;
    }
  }
};
