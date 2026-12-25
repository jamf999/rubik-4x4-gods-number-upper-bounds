// pairing.h -- the reviewer's exact labelling test: given a set R of wing sets (12 of 24 places) from which the goal is within reach, decide
// whether EVERY pairing of the 24 places has a legal labelling in R.
//
// The wings of a position form 12 pairs, so they give a perfect matching M of the 24 places.  Choosing which wing of each pair is called
// "low" is a transversal S of M.  Its sign is the sign of the map (l_k -> s_k, mate(l_k) -> t_k); renaming the pairs does not change it
// (two equal permutations), swapping the names inside one pair flips it.  With wing parity p the choice S is legal iff sign(S) = p, so
// there are exactly 2048 legal sets for each M.  M is BAD if none of them lies in R.
//
// Search (complete): U = complement of R.  Pairs are fixed one at a time; x = highest free place, y = any other free place.  With k pairs
// fixed and n = 24-2k free places keep two families of (n/2)-subsets T of the free places:
//   E = {T : T + c in U for every choice c on the fixed pairs that takes an even number of y's},   O = the same with an odd number.
// Fixing (x,y):  E' = {T : T+x in E and T+y in O},   O' = {T : T+x in O and T+y in E}.
// A bad M that extends the fixed pairs has all its 2^(n/2-1) free-side choices with an even number of y's in one of E, O and all those with an
// odd number in the other, so a node with |E| or |O| below 2^(n/2-1) is cut.  At n = 0 the sign of the choice "all x" tells which family has to
// contain the empty set.  Families are bit arrays indexed by the mask of free places (2^24 bits = 2 MB at the top).
#pragma once
#include "cube.h"
static const size_t BW = 1u << 18;  // 2^24 bits in 64-bit words
typedef vector<u64> Bits;           // set of masks
static inline bool has(const Bits& b, u32 m) { return b[m >> 6] >> (m & 63) & 1; }
static inline void put(Bits& b, u32 m) { b[m >> 6] |= 1ull << (m & 63); }
static u64 countBits(const Bits& b) { u64 n = 0; for (u64 w : b) n += __builtin_popcountll(w); return n; }
static Bits allTwelve() { Bits b(BW, 0); for (u32 m = 0; m <= ALL24; m++) if (__builtin_popcount(m) == 12) put(b, m); return b; }

struct Pairing { int x[12], y[12]; };  // the search calls x "even side"
// sets of M that are legal at parity p, listed from the definition
static void legalSets(const Pairing& M, int p, vector<u32>& out) {
  out.clear();
  u8 s[12], t[12];
  for (int c = 0; c < 4096; c++) {
    u32 S = 0;
    for (int k = 0; k < 12; k++) s[k] = c >> k & 1 ? M.y[k] : M.x[k], t[k] = c >> k & 1 ? M.x[k] : M.y[k], S |= 1u << s[k];
    if (signOfLabelling(s, t) == p) out.push_back(S);
  }
}

struct PairSearch {
  vector<u64> E[13], O[13];
  int pt[13][24];
  Pairing M;
  int p = 0;
  u64 nodes[13], limit = 0, wrongSign = 0;
  u64 total = 0;
  const Bits* U = nullptr;
  std::function<bool(const Pairing&)> onBad;  // return true to stop at the first one
  PairSearch() { for (int k = 0; k <= 12; k++) { int n = 24 - 2 * k; E[k].resize(n >= 6 ? 1u << (n - 6) : 1); O[k].resize(E[k].size()); } }
  static inline u64 fold(u64 v, int i) {  // keep the bits whose index has bit i = 0 and close the gaps: 64 -> 32 bits
    static const u64 K[6] = {0x5555555555555555ull, 0x3333333333333333ull, 0x0f0f0f0f0f0f0f0full, 0x00ff00ff00ff00ffull, 0x0000ffff0000ffffull, 0x00000000ffffffffull};
    v &= K[i];
    for (int j = i; j < 5; j++) v = (v | v >> (1u << j)) & K[j + 1];
    return v;
  }
  template <int I> static inline u64 foldT(u64 v) {
    static const u64 K[6] = {0x5555555555555555ull, 0x3333333333333333ull, 0x0f0f0f0f0f0f0f0full, 0x00ff00ff00ff00ffull, 0x0000ffff0000ffffull, 0x00000000ffffffffull};
    v &= K[I];
    if (I <= 0) v = (v | v >> 1) & K[1];
    if (I <= 1) v = (v | v >> 2) & K[2];
    if (I <= 2) v = (v | v >> 4) & K[3];
    if (I <= 3) v = (v | v >> 8) & K[4];
    if (I <= 4) v = (v | v >> 16) & K[5];
    return v;
  }
  // r(T) = a(T without place i) & b(T with place i), a and b over m+1 places, r over m places; w = words of r (m >= 6); returns |r|
  template <int I> static u64 joinLow(const u64* a, const u64* b, u64* r, size_t w) {
    u64 n = 0;
    for (size_t j = 0; j < w; j++) {
      u64 u0 = a[2 * j] & (b[2 * j] >> (1u << I)), u1 = a[2 * j + 1] & (b[2 * j + 1] >> (1u << I));
      u64 v = foldT<I>(u0) | foldT<I>(u1) << 32;
      r[j] = v;
      n += __builtin_popcountll(v);
    }
    return n;
  }
  static u64 join(const u64* a, const u64* b, u64* r, int m, int i) {
    if (m < 6) {  // everything in one word
      u64 v = fold((a[0] & (b[0] >> (1u << i))), i) & ((m == 0 ? 1ull : (1ull << (1u << m)) - 1));
      r[0] = v;
      return __builtin_popcountll(v);
    }
    const size_t w = (size_t)1 << (m - 6);
    switch (i) {
      case 0: return joinLow<0>(a, b, r, w);
      case 1: return joinLow<1>(a, b, r, w);
      case 2: return joinLow<2>(a, b, r, w);
      case 3: return joinLow<3>(a, b, r, w);
      case 4: return joinLow<4>(a, b, r, w);
      case 5: return joinLow<5>(a, b, r, w);
    }
    const size_t g = (size_t)1 << (i - 6);
    u64 n = 0;
    for (size_t j = 0; j < w; j += g) {
      const u64 *A = a + 2 * j, *B = b + 2 * j + g;
      u64* R = r + j;
      for (size_t q = 0; q < g; q++) { u64 v = A[q] & B[q]; R[q] = v; n += __builtin_popcountll(v); }
    }
    return n;
  }
  bool leaf() {
    u8 s[12], t[12];
    for (int k = 0; k < 12; k++) s[k] = M.x[k], t[k] = M.y[k];
    const int sg = signOfLabelling(s, t);
    const bool e = E[12][0] & 1, o = O[12][0] & 1;
    if (!((e && sg == p) || (o && sg != p))) { wrongSign++; return false; }
    vector<u32> L;  // confirm from the definition
    legalSets(M, p, L);
    NEED(L.size() == 2048, "%zu legal sets", L.size());
    for (u32 S : L) NEED(has(*U, S), "the search reports a pairing with a legal set in R");
    return onBad ? onBad(M) : true;
  }
  int rec(int k) {  // 0 none, 1 stop, 2 node limit
    if (k == 12) return leaf();
    const int n = 24 - 2 * k;  // free places pt[k][0..n-1]
    const size_t half = n - 1 >= 6 ? (size_t)1 << (n - 1 - 6) : 0;
    u64 e1, e0, o1, o0;
    const u64 *Ex, *En, *Ox, *On;  // halves with x (highest place) in / not in the set
    if (half) Ex = &E[k][half], En = &E[k][0], Ox = &O[k][half], On = &O[k][0];
    else {
      const u64 lowMask = (1ull << (1u << (n - 1))) - 1;
      e1 = E[k][0] >> (1u << (n - 1)) & lowMask, e0 = E[k][0] & lowMask, o1 = O[k][0] >> (1u << (n - 1)) & lowMask, o0 = O[k][0] & lowMask;
      Ex = &e1, En = &e0, Ox = &o1, On = &o0;
    }
    const u64 need = n - 2 >= 2 ? 1ull << ((n - 2) / 2 - 1) : 0;
    M.x[k] = pt[k][n - 1];
    for (int i = 0; i < n - 1; i++) {
      nodes[k + 1]++;
      if (limit && ++total > limit) return 2;
      u64 a = join(Ex, On, E[k + 1].data(), n - 2, i);
      if (a < need) continue;
      u64 b = join(Ox, En, O[k + 1].data(), n - 2, i);
      if (b < need || (!need && !a && !b)) continue;
      M.y[k] = pt[k][i];
      for (int j = 0, q = 0; j < n - 1; j++) if (j != i) pt[k + 1][q++] = pt[k][j];
      if (int r = rec(k + 1)) return r;
    }
    return 0;
  }
  // 0: every pairing has a legal set outside U.  1: stopped at a bad pairing (in M).  2: node limit reached.
  int run(const Bits& u, const Bits& all12, int parity, u64 nodeLimit = 0) {
    U = &u, p = parity, limit = nodeLimit, total = 0, wrongSign = 0;
    memset(nodes, 0, sizeof nodes);
    E[0] = u, O[0] = all12;
    for (int i = 0; i < 24; i++) pt[0][i] = i;
    return rec(0);
  }
  u64 allNodes() const { u64 s = 0; for (u64 v : nodes) s += v; return s; }
};
