// pairs.h -- the exact labelling test of the SSTM 51 review: does EVERY pairing of the places have a legal set in R?
//
// N places (24; smaller N only in pairs_test.cpp), U = the N/2-sets that are NOT in R.  U is closed under complement, because exchanging all
// names is legal (N/2 is even).  A pairing M is BAD for parity p if all its legal sets (one place of each pair, sgn = p) lie in U.
//
// The search fixes pairs one at a time: x = the highest free place, y = any other free place.  With k pairs fixed, F the free places,
// n = |F| = N - 2k, a "choice" c takes one place of every fixed pair; it is even or odd by its number of y's.  Two families of n/2-sets T of F:
//     E = { T : T + c is in U for every even choice c }          O = { T : T + c is in U for every odd choice c }.
// Fixing (x,y):   E' = { T : T+x in E, T+y in O },   O' = { T : T+x in O, T+y in E }.                                                        (1)
// Complements: (T + c)^c = (F-T) + c^c and c^c has k - (number of y's of c) y's, so
//     k even:  E and O are closed under T -> F-T: only the sets that contain the highest free place are stored;
//     k odd:   O = { F-T : T in E }: only E is stored.
// If a bad M extends the fixed pairs, its 2^(n/2) free choices are split evenly into even and odd ones; one half lies in E, the other in O.  So
// |E|, |O| >= 2^(n/2-1), else the node is dropped.  At n = 0 the sign of "all x" says which family must hold {}.
// Early test.  Let h be the highest free place and z the next one.  Among the 2^(n/2-1) even (or odd) free choices of M at least 2^(n/2-3) contain h and
// not z: exactly that many if h and z are in different pairs (two of the n/2 >= 3 pairs are fixed), twice as many if they are a pair.  And exactly
// half of them leave out h.  So a part of E or O is made first and the node is dropped if that part is too small.  These counts are the only pruning.
// Every candidate is confirmed from the definition before it is reported, and "no bad pairing" means that the tree was searched completely.
#pragma once
#include "geo.h"

static inline u64 bitrev(u64 v) { return __builtin_bitreverse64(v); }
template <int I> static inline u64 squash(u64 v) {  // the 32 bits of v whose index has bit I = 0, closed up
  constexpr u64 K[6] = {0x5555555555555555ull, 0x3333333333333333ull, 0x0f0f0f0f0f0f0f0full, 0x00ff00ff00ff00ffull, 0x0000ffff0000ffffull, 0xffffffffull};
  v &= K[I];
  if constexpr (I <= 0) v = (v | v >> 1) & K[1];
  if constexpr (I <= 1) v = (v | v >> 2) & K[2];
  if constexpr (I <= 2) v = (v | v >> 4) & K[3];
  if constexpr (I <= 3) v = (v | v >> 8) & K[4];
  if constexpr (I <= 4) v = (v | v >> 16) & K[5];
  return v;
}
static inline u64 squashAt(u64 v, int i) { switch (i) { case 0: return squash<0>(v); case 1: return squash<1>(v); case 2: return squash<2>(v); case 3: return squash<3>(v); case 4: return squash<4>(v); default: return squash<5>(v); } }

// A and B are families over q places.  r(T) = A(T, place pos absent) and B(T, place pos present), T over q-1 places.  Only words j0 <= j < j1 of r are
// made (stored from r[0]); returns their number of sets.  Needs q-1 >= 6.
template <int P> static u64 joinInWord(const u64* A, const u64* B, u64* r, size_t j0, size_t j1) {
  u64 n = 0;
  for (size_t j = j0; j < j1; j++) {
    const u64 u = A[2 * j] & (B[2 * j] >> (1u << P)), v = A[2 * j + 1] & (B[2 * j + 1] >> (1u << P));
    const u64 w = squash<P>(u) | squash<P>(v) << 32;
    r[j - j0] = w, n += __builtin_popcountll(w);
  }
  return n;
}
static u64 join(const u64* A, const u64* B, u64* r, int pos, size_t j0, size_t j1) {
  if (pos == 6) {  // r[j] = A[2j] & B[2j+1]
    u64 n = 0;
    for (size_t j = j0; j < j1; j++) { const u64 w = A[2 * j] & B[2 * j + 1]; r[j - j0] = w, n += __builtin_popcountll(w); }
    return n;
  }
  switch (pos) {
    case 0: return joinInWord<0>(A, B, r, j0, j1);
    case 1: return joinInWord<1>(A, B, r, j0, j1);
    case 2: return joinInWord<2>(A, B, r, j0, j1);
    case 3: return joinInWord<3>(A, B, r, j0, j1);
    case 4: return joinInWord<4>(A, B, r, j0, j1);
    case 5: return joinInWord<5>(A, B, r, j0, j1);
  }
  const size_t g = (size_t)1 << (pos - 6);
  u64 n = 0;
  for (size_t j = j0; j < j1;) {
    const size_t e = std::min(j1, (j / g + 1) * g), base = j / g * g;  // words j..e-1 lie in one block of r
    const u64 *a = A + base + j, *b = B + base + g + j;                // index 2*base + (j - base)
    u64* o = r + (j - j0);
    const size_t m = e - j;
    for (size_t i = 0; i < m; i++) { const u64 w = a[i] & b[i]; o[i] = w, n += __builtin_popcountll(w); }
    j = e;
  }
  return n;
}
static inline u64 joinSmall(u64 A, u64 B, int q, int pos) { return squashAt(A & (B >> (1u << pos)), pos) & ((1ull << (1u << (q - 1))) - 1); }  // q <= 6

struct PairSearch {
  int N = 24, p = 0;
  const u64* U = nullptr;                       // bit m = the set m is NOT in R; 2^N bits
  u64 nodes[13], total = 0, limit = 0, leaves = 0;
  int X[12], Y[12];                             // the fixed pairs
  bool found = false, over = false;
  PairSearch(int n = 24) : N(n) {
    REQ(N % 4 == 0 && N >= 8 && N <= 24, "N must be 8, 12, 16, 20 or 24");
    for (int k = 0; k <= N / 2; k++) {
      const int f = N - 2 * k, q = k & 1 ? f : f - 1;       // places of the stored arrays
      const size_t w = q > 6 ? (size_t)1 << (q - 6) : 1;
      e[k].resize(w), o[k].resize(w), rv[k].resize(w);
    }
  }
  static int sign(const int* s, const int* t, int half) { u8 a[24]; for (int k = 0; k < half; k++) a[k] = s[k], a[k + half] = t[k]; return permParity(a, 2 * half); }
  bool inU(u32 m) const { return U[m >> 6] >> (m & 63) & 1; }
  // all legal sets of the pairing in X, Y lie in U?  (from the definition, nothing from the search)
  bool confirm() const {
    const int h = N / 2;
    int cnt = 0;
    for (int c = 0; c < 1 << h; c++) {
      int s[12], t[12];
      u32 m = 0;
      for (int k = 0; k < h; k++) s[k] = c >> k & 1 ? Y[k] : X[k], t[k] = c >> k & 1 ? X[k] : Y[k], m |= 1u << s[k];
      if (sign(s, t, h) != p) continue;
      cnt++;
      if (!inU(m)) return false;
    }
    REQ(cnt == 1 << (h - 1), "number of legal sets");
    return true;
  }
  // true = every pairing has a legal set in R.  false = found (a bad pairing in X, Y) or over (node limit)
  bool run(const u64* u, int parity, u64 nodeLimit = 0) {
    U = u, p = parity, limit = nodeLimit, total = leaves = 0, found = over = false;
    memset(nodes, 0, sizeof nodes);
    const size_t w = (size_t)1 << (N - 6), h = w / 2;
    // root, k = 0: E = U, O = all sets; stored: the sets with the highest place
    REQ(N - 1 >= 7, "root size");
    memcpy(e[0].data(), u + h, h * 8);
    std::fill(o[0].begin(), o[0].end(), ~0ull);
    for (int i = 0; i < N; i++) pl[0][i] = i;
    even(0);
    return !found && !over;
  }

 private:
  vector<u64> e[13], o[13], rv[13];
  int pl[13][24];  // free places, increasing
  bool count(int k) { nodes[k]++; if (limit && ++total > limit) over = true; return over; }
  void child(int k, int n, int pos) { X[k] = pl[k][n - 1], Y[k] = pl[k][pos]; int m = 0; for (int j = 0; j < n - 1; j++) if (j != pos) pl[k + 1][m++] = pl[k][j]; }
  void even(int k) {  // n = N-2k is 0 mod 4, n >= 4
    const int n = N - 2 * k, q = n - 1;
    const u64 need = 1ull << (n / 2 - 2);
    const u64* A = e[k].data();
    if (q <= 6) {  // n = 4: families over 3 places, 8 bits
      const u64 B = bitrev(o[k][0]) >> (64 - (1u << q));
      for (int pos = q - 1; pos >= 0 && !found; pos--) {
        if (count(k + 1)) return;
        const u64 v = joinSmall(A[0], B, q, pos);
        if ((u64)__builtin_popcountll(v) < need) continue;
        e[k + 1][0] = v, child(k, n, pos), odd(k + 1);
        if (over) return;
      }
      return;
    }
    const size_t w = (size_t)1 << (q - 6);
    u64* B = rv[k].data();  // O without x, from O with x by complement
    for (size_t i = 0; i < w; i++) B[i] = bitrev(o[k][w - 1 - i]);
    u64* out = e[k + 1].data();
    const size_t W = w / 2, H = W / 2;  // the first half: sets without the highest free place
    for (int pos = q - 1; pos >= 0 && !found; pos--) {
      if (count(k + 1)) return;
      if (H) {
        const u64 c = join(A, B, out, pos, 0, H);
        if (c < need / 2 || c + join(A, B, out + H, pos, H, W) < need) continue;
      } else if (join(A, B, out, pos, 0, W) < need) continue;
      child(k, n, pos), odd(k + 1);
      if (over) return;
    }
  }
  void odd(int k) {  // n = 2 mod 4
    const int n = N - 2 * k, q = n - 1;
    if (n == 2) {
      leaves++;
      X[k] = pl[k][1], Y[k] = pl[k][0];
      const int kappa = p ^ sign(X, Y, N / 2);      // 0: the legal choices are the even ones
      if (!(e[k][0] >> (kappa ? 1 : 2) & 1)) return;  // even: {x} in E;  odd: {y} in E
      REQ(confirm(), "the search reports a pairing that has a legal set in R");
      found = true;
      return;
    }
    const u64 need = 1ull << (n / 2 - 3);  // half of 2^(m'-1), m' = n/2 - 1: only sets with the next highest place are made
    if (n == 6) {
      const u64 E = e[k][0], R = bitrev(E);
      for (int pos = q - 1; pos >= 0 && !found; pos--) {
        if (count(k + 1)) return;
        const u64 a = joinSmall(E >> 32, R & 0xffffffffu, q, pos) >> 8, b = joinSmall(R >> 32, E & 0xffffffffu, q, pos) >> 8;
        if ((u64)__builtin_popcountll(a) < need || (u64)__builtin_popcountll(b) < need) continue;
        e[k + 1][0] = a, o[k + 1][0] = b, child(k, n, pos), even(k + 1);
        if (over) return;
      }
      return;
    }
    const size_t w = (size_t)1 << (n - 6), h = w / 2, W = h / 2;  // words of E, of its halves, of a family over n-2 places
    const u64* E = e[k].data();
    u64* R = rv[k].data();  // O = complements of E
    for (size_t i = 0; i < w; i++) R[i] = bitrev(E[w - 1 - i]);
    // sets with the next highest place h' are the words W/2 .. W; those without the place below it are the words W/2 .. 3W/4  (W >= 4 as n >= 10)
    const size_t Q = W / 4;
    u64 *oe = e[k + 1].data(), *oo = o[k + 1].data();
    for (int pos = q - 1; pos >= 0 && !found; pos--) {
      if (count(k + 1)) return;
      const u64 a = join(E + h, R, oe, pos, 2 * Q, 3 * Q);
      if (a < need / 2) continue;
      const u64 b = join(R + h, E, oo, pos, 2 * Q, 3 * Q);
      if (b < need / 2) continue;
      if (a + join(E + h, R, oe + Q, pos, 3 * Q, W) < need || b + join(R + h, E, oo + Q, pos, 3 * Q, W) < need) continue;
      child(k, n, pos), even(k + 1);
      if (over) return;
    }
  }
};

// ---------------------------------------------------------------------------------------------- 12-sets of 24 places as bit arrays
typedef vector<u64> SetBits;                       // 2^24 bits
static const size_t SBW = (size_t)1 << 18;
static inline void sbPut(SetBits& b, u32 m) { b[m >> 6] |= 1ull << (m & 63); }
static inline bool sbHas(const SetBits& b, u32 m) { return b[m >> 6] >> (m & 63) & 1; }
static const SetBits& twelve() { static const SetBits b = [] { SetBits x(SBW, 0); for (u32 m = 0; m < 1u << 24; m++) if (__builtin_popcount(m) == 12) sbPut(x, m); return x; }(); return b; }
static u64 sbCount(const SetBits& b) { u64 n = 0; for (u64 v : b) n += __builtin_popcountll(v); return n; }
// R -> the 12-sets not in R; checks that R holds 12-sets only and is closed under complement; returns |R|
static u64 toUnreached(SetBits& R) {
  const SetBits& all = twelve();
  u64 n = 0;
  for (size_t i = 0; i < SBW; i++) { REQ(!(R[i] & ~all[i]), "not a 12-set"); REQ(i >= SBW / 2 || R[i] == bitrev(R[SBW - 1 - i]), "not closed under complement"); n += __builtin_popcountll(R[i]); }
  for (size_t i = 0; i < SBW; i++) R[i] ^= all[i];
  return n;
}
