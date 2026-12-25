// finish3.h -- follow-up to the review: merged stage 3 with the 33 moves (BTM), my own solver for single positions.
//
// STATE at the start of stage 3 (every edge has one wing on LOW and one on HIGH, centre pairs on their axes):
//   P  = pairing: the wing on LOW place l has its partner on HIGH place 12 + P[l];  P is even, 12!/2 = 239,500,800 of them.  Goal: P = identity (all wings paired)
//   u, r, f = spots of the lower-numbered colour on the U/D, R/L and F/B faces (4 of 8, f one of the 12 patterns)
//   b  = parity of the 12 edges (LOW place of edge e) + parity of the corners.
// GOAL: P = identity, every face in one colour, the six face colours are the solved ones seen after a turn of the cube, and b = parity of that turn on the six
//   faces.  Then the cube is a legal 3x3x3: its edges and corners have equal parity relative to the centres.  4 goals for every start.
// SEARCH: iterative deepening.  Turns about one axis commute, so a run of them is taken as ONE step: an element of the group of that axis with its least cost; two steps in
//   a row have different axes.  Lower bound = max(exact distance of P alone, exact distance of (u, r, f, b) alone).  Both tables are found by breadth-first search with
//   the same 33 moves, so the bound never overestimates, and the first solution found is a shortest one.
#pragma once
#include <arm_neon.h>
#include <unistd.h>
#include "geom.h"
namespace zr {
static const u32 NP = 239500800;
static const u32 LW[10] = {19958400, 1814400, 181440, 20160, 2520, 360, 60, 12, 3, 1};  // (11 - i)! / 2
static inline u32 rankP(uint8x16_t P) {
  const u64 lo = vgetq_lane_u64(vreinterpretq_u64_u8(P), 0), hi = vgetq_lane_u64(vreinterpretq_u64_u8(P), 1);
  u64 left = 0xBA9876543210ull;  // nibble v = number of unused values below v
  u32 idx = 0;
  for (int i = 0; i < 10; i++) {
    const int s = ((i < 8 ? lo >> (8 * i) : hi >> (8 * (i - 8))) & 15) * 4;
    idx += (u32)(left >> s & 15) * LW[i];
    left -= 0x111111111110ull << s;
  }
  return idx;
}
static inline uint8x16_t unrankP(u32 idx) {
  u8 p[16] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255};
  u64 list = 0xBA9876543210ull;
  int odd = 0;
  for (int i = 0; i < 10; i++) {
    const u32 c = idx / LW[i];
    idx -= c * LW[i], odd ^= c & 1;
    p[i] = list >> (4 * c) & 15;
    const u64 low = (1ull << (4 * c)) - 1;
    list = (list & low) | (list >> 4 & ~low);
  }
  p[10] = list >> (odd ? 4 : 0) & 15, p[11] = list >> (odd ? 0 : 4) & 15;
  return vld1q_u8(p);
}
struct Step {          // an element of the group of one axis
  int ax, cost;
  u8 mv[4];            // the moves (numbers in MV)
  uint8x16_t ainv, h;  // P' = h o P o a^-1
  u8 u[70], r[70], f[12];
  u8 b;
  P24 c, w;
};
struct Stage3 {
  vector<Step> single, step[3];  // the 33 moves; the steps by axis, cheapest first
  u8 r4[256], m4[70], r12[256];  // 4 of 8 -> number; patterns -> number
  vector<u8> T;                  // distance of P, two per byte
  vector<u64> layers;
  static int cIdx(int u, int r, int f, int b) { return ((u * 70 + r) * 12 + f) * 2 + b; }
  static uint8x16_t act(uint8x16_t P, const Step& s) { return vqtbl1q_u8(s.h, vqtbl1q_u8(P, s.ainv)); }
  static u8 spots8(const P24& c, int base, u8 set) {
    u8 q = 0;
    for (int i = 0; i < 8; i++)
      if (set >> i & 1) {
        const int j = c[base + i] - base;
        REQ(j >= 0 && j < 8, "a stage 3 move takes a centre to another axis");
        q |= 1 << j;
      }
    return q;
  }
  Step make(int ax, const P24& c, const P24& w, int kodd, const vector<int>& mv) {
    Step s;
    s.ax = ax, s.cost = mv.size(), s.c = c, s.w = w;
    for (size_t i = 0; i < mv.size(); i++) s.mv[i] = mv[i];
    u8 a[12], ai[16], h[16];
    memset(ai, 255, 16), memset(h, 255, 16);
    for (int l = 0; l < 12; l++) {
      REQ(w[l] < 12 && w[12 + l] >= 12, "a stage 3 move breaks LOW");
      a[l] = w[l], ai[w[l]] = l, h[l] = w[12 + l] - 12;
    }
    REQ(permParity(a, 12) == permParity(h, 12), "a stage 3 move changes the parity of P");
    s.ainv = vld1q_u8(ai), s.h = vld1q_u8(h);
    s.b = permParity(a, 12) ^ kodd;
    for (int i = 0; i < 70; i++) s.u[i] = r4[spots8(c, 16, m4[i])], s.r[i] = r4[spots8(c, 8, m4[i])];
    for (int i = 0; i < 12; i++) {
      s.f[i] = r12[spots8(c, 0, P12[i])];
      REQ(s.f[i] < 12, "a stage 3 move leaves the patterns");
    }
    return s;
  }
  Stage3() {
    memset(r4, 255, sizeof r4), memset(r12, 255, sizeof r12);
    int n = 0;
    for (int v = 0; v < 256; v++)
      if (__builtin_popcount(v) == 4) m4[n] = v, r4[v] = n++;
    REQ(n == 70 && P12.size() == 12, "patterns");
    for (int i = 0; i < 12; i++) r12[P12[i]] = i;
    for (int m : MV3) single.push_back(make(MV[m].ax, MV[m].c, MV[m].w, MV[m].kodd, {m}));
    for (int ax = 0; ax < 3; ax++) {  // the group of an axis, breadth first: least number of moves for every element
      struct El {
        P24 c, w;
        int k;
        vector<int> mv;
      };
      P24 id;
      for (int i = 0; i < 24; i++) id[i] = i;
      vector<El> G{{id, id, 0, {}}};
      std::set<std::pair<P24, P24>> seen{{id, id}};
      for (size_t i = 0; i < G.size(); i++)
        for (int m : MV3)
          if (MV[m].ax == ax) {
            El e{then(G[i].c, MV[m].c), then(G[i].w, MV[m].w), G[i].k ^ MV[m].kodd, G[i].mv};
            e.mv.push_back(m);
            if (seen.insert({e.c, e.w}).second) G.push_back(e);
          }
      REQ(G.size() == (ax == 2 ? 16u : 64u), "group of an axis: %zu", G.size());  // 2^4 and 4 * 4 * 2 * 2
      for (size_t i = 1; i < G.size(); i++) step[ax].push_back(make(ax, G[i].c, G[i].w, G[i].k, G[i].mv));
    }
  }
  // distances of P alone
  void buildP(bool say) {
    vector<u8> D(NP, 255);
    alignas(16) u8 id[16] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 255, 255, 255, 255};
    REQ(rankP(vld1q_u8(id)) == 0, "rank of the identity");
    D[0] = 0;
    u64 front = 1, seen = 1;
    layers = {1};
    const size_t CH = 1 << 16;
    for (int d = 0; seen < NP; d++) {
      std::atomic<u64> cnt(0);
      const bool pull = front > NP / 12;
      parFor((NP + CH - 1) / CH, 1, [&](size_t c, int) {
        u64 n = 0;
        for (u32 i = c * CH, e = std::min<u64>(NP, (c + 1) * CH); i < e; i++) {
          if (!pull) {
            if (D[i] != d) continue;
            const uint8x16_t P = unrankP(i);
            for (auto& s : single) {
              const u32 j = rankP(act(P, s));
              u8 x = 255;
              if (D[j] == 255 && __atomic_compare_exchange_n(&D[j], &x, (u8)(d + 1), false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) n++;
            }
          } else {
            if (D[i] != 255) continue;
            const uint8x16_t P = unrankP(i);
            for (auto& s : single)
              if (__atomic_load_n(&D[rankP(act(P, s))], __ATOMIC_RELAXED) == d) {
                __atomic_store_n(&D[i], (u8)(d + 1), __ATOMIC_RELAXED), n++;
                break;
              }
          }
        }
        cnt += n;
      });
      REQ(cnt, "pairings: %llu of %u reached", seen, NP);
      front = cnt, seen += cnt, layers.push_back(cnt);
      if (say) printf("  pairings at distance %d: %llu  (%s, %.0f s)\n", d + 1, front, pull ? "pull" : "push", secs());
    }
    REQ(seen == NP && layers.size() < 16, "pairings");
    T.assign(NP / 2, 0);
    parFor((NP / 2 + CH - 1) / CH, 1, [&](size_t c, int) {
      for (size_t i = c * CH, e = std::min<size_t>(NP / 2, (c + 1) * CH); i < e; i++) T[i] = D[2 * i] | D[2 * i + 1] << 4;
    });
  }
  int distP(u32 i) const { return T[i >> 1] >> (4 * (i & 1)) & 15; }
  // the same table from the file named by ZR_PDIST (120 MB); it is written there if it does not exist yet.  A file is used only if its layers have the right sizes and
  // 200,000 random entries fit their 33 neighbours: one neighbour is one closer, none more than one.
  void getP(bool say) {
    static const u64 LAYER[13] = {1, 3, 23, 210, 2011, 17428, 161131, 1346111, 10086542, 54413712, 135846076, 37624840, 2712};
    const char* fn = getenv("ZR_PDIST");
    FILE* f = fn ? fopen(fn, "rb") : nullptr;
    if (f) {
      T.assign(NP / 2, 0);
      REQ(fread(T.data(), 1, T.size(), f) == T.size() && fgetc(f) == EOF, "%s has the wrong size", fn);
      fclose(f);
    } else buildP(say);
    u64 n[16] = {0};
    for (u8 x : T) n[x & 15]++, n[x >> 4]++;
    for (int d = 0; d < 16; d++) REQ(n[d] == (d < 13 ? LAYER[d] : 0), "pairings at distance %d: %llu", d, n[d]);
    std::mt19937_64 rng(3);
    for (int i = 0; i < 200000; i++) {
      const u32 a = i ? rng() % NP : 0;
      const uint8x16_t P = unrankP(a);
      int least = 99, most = 0;
      for (auto& s : single) least = std::min(least, distP(rankP(act(P, s)))), most = std::max(most, distP(rankP(act(P, s))));
      REQ(a ? least == distP(a) - 1 && most <= distP(a) + 1 : distP(a) == 0, "a wrong distance in the table of pairings");
    }
    if (fn && !f) {
      const string tmp = string(fn) + ".part" + std::to_string(getpid());
      f = fopen(tmp.c_str(), "wb");
      REQ(f && fwrite(T.data(), 1, T.size(), f) == T.size() && !fclose(f) && !rename(tmp.c_str(), fn), "cannot write %s", fn);
    }
    if (say) printf("table of pairings ready, longest distance 12  (%.0f s)\n", secs());
  }
  // distances of (u, r, f, b) alone to a set of goals
  vector<u8> buildC(const vector<int>& goals) const {
    vector<u8> C(70 * 70 * 12 * 2, 255);
    vector<int> q;
    for (int g : goals) C[g] = 0, q.push_back(g);
    for (size_t k = 0; k < q.size(); k++) {
      const int x = q[k], b = x & 1, f = x / 2 % 12, r = x / 24 % 70, u = x / 1680;
      for (auto& s : single) {
        const int y = cIdx(s.u[u], s.r[r], s.f[f], b ^ s.b);
        if (C[y] == 255) C[y] = C[x] + 1, q.push_back(y);
      }
    }
    return C;
  }
  struct Search {
    const Stage3& S;
    const vector<u8>& C;
    u64 nodes = 0, limit = 0;  // children looked at; 0 = no limit
    vector<const Step*> path;
    bool out = false;
    Search(const Stage3& s, const vector<u8>& c) : S(s), C(c) {}
    bool dfs(uint8x16_t P, int u, int r, int f, int b, int last, int left) {
      struct Kid {
        const Step* s;
        uint8x16_t P;
        u32 idx;
      } kid[144];  // at the root all three axes are allowed: 63 + 63 + 15 = 141 steps
      int n = 0;
      for (int ax = 0; ax < 3; ax++) {
        if (ax == last) continue;
        for (const Step& s : S.step[ax]) {
          if (s.cost > left) break;
          if (C[cIdx(s.u[u], s.r[r], s.f[f], b ^ s.b)] > left - s.cost) continue;
          Kid& k = kid[n++];
          k.s = &s, k.P = act(P, s), k.idx = rankP(k.P);
          __builtin_prefetch(&S.T[k.idx >> 1]);
        }
      }
      nodes += n;
      if (limit && nodes > limit) return out = true, false;
      for (int i = 0; i < n; i++) {
        const Step& s = *kid[i].s;
        const int l = left - s.cost;
        if (S.distP(kid[i].idx) > l) continue;
        path.push_back(&s);
        if (l == 0) return true;  // both distances are 0: a goal
        if (dfs(kid[i].P, s.u[u], s.r[r], s.f[f], b ^ s.b, s.ax, l)) return true;
        path.pop_back();
        if (out) return false;
      }
      return false;
    }
    // shortest solution with at most `most` moves: its length, -1 if there is none, -2 if the node limit was hit (then `reached` = lengths up to it excluded)
    int solve(uint8x16_t P, int u, int r, int f, int b, int most, int& reached) {
      path.clear(), nodes = 0, out = false;
      int d = std::max<int>(S.distP(rankP(P)), C[cIdx(u, r, f, b)]);
      reached = d - 1;
      if (d == 0) return 0;
      for (; d <= most; d++) {
        if (dfs(P, u, r, f, b, -1, d)) return d;
        if (out) return -2;
        reached = d;
      }
      return -1;
    }
  };
};
}  // namespace zr
