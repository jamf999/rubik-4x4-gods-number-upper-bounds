// fam.h -- exact distances from "centres at a stage 1' target" to the stage 3 entry set, by meeting in the middle on words.
//
// Merged state: centre spots of pair A (a), of colour B inside a (a1), of pair B (b), wing set w labelled low, wing permutation parity p.
// ENTRY = { (q(z-axis spots), q(P), q(y-axis spots), q(LOW) or its complement, 0) : q a rotation, P in P12 }   (144 states).
// For a column = centre target with a on the z axis (12 patterns x b on y or x) and a parity p,
//     D[column][w] = least number of unit moves from (column, w) to ENTRY, exact up to 7 (99 = more than 7).
// Method: all states within 3 unit moves of ENTRY are listed (plain search on raw states, no symmetry reduction); from the column every
// word of at most 4 unit moves is applied; whenever the centres and parity meet a listed state (.., w'), w = word^-1(w') is at distance
// <= length + depth.  A shortest solution of length L <= 7 is found at its min(L,4)-th position, so D is exact up to 7.
// (OBTM cost-2 turns are two unit moves and a rotation, ENTRY is rotation invariant and rotations conjugate unit moves to unit moves, so
//  counting unit moves gives OBTM cost; see geomcheck.)
#pragma once
#include "geom.h"
struct Centre { u32 a, a1, b; };
static inline u64 centreKey(u32 a, u32 a1, u32 b, int p) { return (u64)a | (u64)(a1 | b) << 24 | (u64)p << 48; }  // b and a are disjoint, a1 inside a
static inline void unCentreKey(u64 k, Centre& c, int& p) { c.a = k & FULL24; u32 y = k >> 24 & FULL24; c.a1 = c.a & y; c.b = y & ~c.a; p = k >> 48 & 1; }
struct BState { u64 k; u32 w; u32 d; };
static inline bool bLess(const BState& x, const BState& y) { return x.k != y.k ? x.k < y.k : x.w < y.w; }
static inline bool bSame(const BState& x, const BState& y) { return x.k == y.k && x.w == y.w; }
struct Family {
  std::vector<BState> ball;                              // sorted by (k, w)
  std::vector<std::pair<u64, std::pair<u32, u32>>> grp;  // centre key -> range in ball
  std::vector<u32> hash;                                 // open addressing into grp
  u32 hmask = 0;
  std::vector<u64> layer;                                // layer sizes of the ball
  static inline u64 mix(u64 k) { k ^= k >> 29; k *= 0xBF58476D1CE4E5B9ull; k ^= k >> 32; return k; }
  static std::vector<BState> entrySet() {
    std::vector<BState> v;
    for (int q : ROTS) for (u32 p : P12[2]) for (int c = 0; c < 2; c++)
      v.push_back({centreKey(SXI[q](AX[2]), SXI[q](p), SXI[q](AX[1]), 0), c ? FULL24 ^ SWI[q](LOWW) : SWI[q](LOWW), 0});
    std::sort(v.begin(), v.end(), bLess);
    v.erase(std::unique(v.begin(), v.end(), bSame), v.end());
    return v;
  }
  static BState step(const BState& s, int u) {
    Centre c;
    int p;
    unCentreKey(s.k, c, p);
    return {centreKey(UX[u](c.a), UX[u](c.a1), UX[u](c.b), p ^ UODD[u]), UW[u](s.w), s.d + 1};
  }
  void build(int radius) {
    std::vector<std::vector<BState>> L{entrySet()};
    REQUIRE(L[0].size() == 144, "entry set has %zu states", L[0].size());
    for (int d = 0; d < radius; d++) {
      std::vector<BState> n;
      n.reserve(L[d].size() * 36);
      for (auto& s : L[d]) for (int u = 0; u < 36; u++) n.push_back(step(s, u));
      std::sort(n.begin(), n.end(), bLess);
      n.erase(std::unique(n.begin(), n.end(), bSame), n.end());
      std::vector<BState> o;
      for (auto& s : n) if (!std::binary_search(L[d].begin(), L[d].end(), s, bLess) && (d == 0 || !std::binary_search(L[d - 1].begin(), L[d - 1].end(), s, bLess))) o.push_back(s);
      L.push_back(o);
    }
    for (auto& l : L) { layer.push_back(l.size()); ball.insert(ball.end(), l.begin(), l.end()); }
    std::sort(ball.begin(), ball.end(), bLess);
    for (size_t i = 0; i < ball.size();) {
      size_t j = i;
      while (j < ball.size() && ball[j].k == ball[i].k) j++;
      grp.push_back({ball[i].k, {(u32)i, (u32)j}});
      i = j;
    }
    u32 n = 1;
    while (n < grp.size() * 3) n <<= 1;
    hmask = n - 1;
    hash.assign(n, ~0u);
    for (u32 g = 0; g < grp.size(); g++) { u32 h = mix(grp[g].first) & hmask; while (hash[h] != ~0u) h = (h + 1) & hmask; hash[h] = g; }
  }
  inline const std::pair<u32, u32>* find(u64 k) const {
    for (u32 h = mix(k) & hmask;; h = (h + 1) & hmask) { u32 g = hash[h]; if (g == ~0u) return nullptr; if (grp[g].first == k) return &grp[g].second; }
  }
  int depthOf(u64 k, u32 w) const {  // 99 if outside the ball
    auto r = find(k);
    if (!r) return 99;
    BState s{k, w, 0};
    auto it = std::lower_bound(ball.begin() + r->first, ball.begin() + r->second, s, bLess);
    return it != ball.begin() + r->second && it->w == w ? (int)it->d : 99;
  }
};
// calls f(length, centre image, wing map, wing parity) for every word of at most maxLen unit moves (turns of one axis in block order, each block once)
template <class F> struct Words {
  int maxLen;
  F f;
  void rec(int len, const Centre& c, const Perm& W, int odd, int lastU) {
    f(len, c, W, odd);
    if (len == maxLen) return;
    for (int u = 0; u < 36; u++) {
      if (lastU >= 0) {
        const Block &x = MV[UNIT[u]].b, &y = MV[UNIT[lastU]].b;
        if (x.ax == y.ax && (x.lo < y.lo || (x.lo == y.lo && x.hi <= y.hi))) continue;  // same axis: blocks in increasing order, never twice
      }
      Perm V;
      const Perm& m = MV[UNIT[u]].a.w;
      for (int i = 0; i < 24; i++) V[i] = m[W[i]];
      rec(len + 1, {UX[u](c.a), UX[u](c.a1), UX[u](c.b)}, V, odd ^ UODD[u], u);
    }
  }
};
static const int NCOL = 48;
static inline Centre columnCentre(int col) { return {AX[2], P12[2][col / 4], AX[(col >> 1 & 1) ? 0 : 1]}; }  // col = (pattern * 2 + (b on x)) * 2 + parity
static int columnOf(u32 a, u32 a1, u32 b, int p) {
  if (a != AX[2] || (b != AX[0] && b != AX[1])) return -1;
  auto it = std::find(P12[2].begin(), P12[2].end(), a1);
  return it == P12[2].end() ? -1 : (int)(((it - P12[2].begin()) * 2 + (b == AX[0])) * 2 + p);
}
// D for all 48 columns; words of length <= fwd, ball of radius `back`; exact up to fwd + back
static std::vector<std::vector<u8>> familyDistances(const Family& B, const SubsetIndex<12>& R, int fwd) {
  std::vector<std::vector<u8>> D(NCOL, std::vector<u8>(R.set.size(), 99));
  parFor(NCOL / 2, 1, [&](size_t z, int) {
    Centre c = columnCentre(z * 2);
    Perm id;
    for (int i = 0; i < 24; i++) id[i] = i;
    auto visit = [&](int len, const Centre& e, const Perm& W, int odd) {
      Img back;
      bool ready = false;
      for (int p2 = 0; p2 < 2; p2++) {
        auto r = B.find(centreKey(e.a, e.a1, e.b, p2));
        if (!r) continue;
        if (!ready) back = Img(inverseOf(W)), ready = true;
        auto& T = D[z * 2 + (p2 ^ odd)];
        for (u32 i = r->first; i < r->second; i++) {
          u32 w = R(back(B.ball[i].w));
          u8 d = len + B.ball[i].d;
          if (d < T[w]) T[w] = d;
        }
      }
    };
    Words<decltype(visit)> E{fwd, visit};
    E.rec(0, c, id, 0, -1);
  });
  return D;
}
