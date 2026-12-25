// pairing.h -- is there a wing pairing for which no legal labelling lies in a given reach set?  Complete search.
//
// The 24 wings form 12 edges, so a position gives a perfect matching M of the 24 wing places.  Calling one wing of every edge "low" picks a transversal S of M; the
// sign of (S, M) is the sign of the map home places -> places (labelSign).  Exchanging the two names of one edge changes the sign.  A labelling is LEGAL iff it differs
// from the true names in an even number of edges, i.e. iff its sign is the wing parity p.  So a position with pairing M and parity p has exactly 2,048 legal sets S.
// M is BAD for (U, p), U = the 12-sets that are NOT reached, iff all its 2,048 legal sets lie in U.
//
// SEARCH.  Fix pairs {x, y} one after the other, x = the last free place, y = any other free place.  After k pairs, with F = the 24 - 2k free places, keep
//      A = { T in F, |T| = 12 - k :  T + c in U for every choice c from the fixed pairs that takes an EVEN number of y's }
//      B = the same with an ODD number of y's.           k = 0: A = U, B = all 12-sets (there is no odd choice).
//   New pair {x, y}:   A' = { T : T+x in A and T+y in B },   B' = { T : T+x in B and T+y in A }.
//   A bad M through the fixed pairs: its legal sets are those with an even number of y's, or those with an odd number.  So its 2^(12-k) choices T on the free
//   places split by their number of y's: one half lies in A and the other half in B (or the other way round).  Hence |A|, |B| >= 2^(11-k); otherwise cut.
//   At k = 12 the sign of (all x) tells whether A or B has to hold the empty set.  Every hit is confirmed from the definition.
// Sets T are indexed by the mask of positions in the list of free places, families are bit arrays of 2^(24-2k) bits.
// Sizes are counted before a family is written, so hopeless pairs cost only an AND and a population count.
#pragma once
#include "stage2.h"
namespace zr {
struct Match {
  u8 x[12], y[12];
};
static void legalSets(const Match& M, int p, vector<u32>& out) {  // straight from the definition
  out.clear();
  for (int c = 0; c < 4096; c++) {
    u8 s[12], t[12];
    u32 S = 0;
    for (int e = 0; e < 12; e++) {
      const bool sw = c >> e & 1;
      s[e] = sw ? M.y[e] : M.x[e], t[e] = sw ? M.x[e] : M.y[e], S |= 1u << s[e];
    }
    if (labelSign(s, t) == p) out.push_back(S);
  }
}
static const u64 KEEP[6] = {0x5555555555555555ull, 0x3333333333333333ull, 0x0f0f0f0f0f0f0f0full, 0x00ff00ff00ff00ffull, 0x0000ffff0000ffffull, 0x00000000ffffffffull};
template<int I> static inline u64 squeezeBit(u64 v) {  // v holds bits only where index bit I is 0; the 32 of them are moved together
  if (I <= 0) v = (v | v >> 1) & KEEP[1];
  if (I <= 1) v = (v | v >> 2) & KEEP[2];
  if (I <= 2) v = (v | v >> 4) & KEEP[3];
  if (I <= 3) v = (v | v >> 8) & KEEP[4];
  if (I <= 4) v = (v | v >> 16) & KEEP[5];
  return v;
}
// Families over m + 1 places (P: sets with x taken out, Q: sets without x); y = place i of the m + 1.   result(T) = P(T) and Q(T + y), over m places.
template<int I> static u64 sizeLow(const u64* P, const u64* Q, size_t w) {
  u64 n = 0;
  for (size_t j = 0; j < 2 * w; j++) n += __builtin_popcountll(P[j] & (Q[j] >> (1u << I)) & KEEP[I]);
  return n;
}
template<int I> static void joinLow(const u64* P, const u64* Q, u64* r, size_t w) {
  for (size_t j = 0; j < w; j++) {
    const u64 a = P[2 * j] & (Q[2 * j] >> (1u << I)) & KEEP[I], b = P[2 * j + 1] & (Q[2 * j + 1] >> (1u << I)) & KEEP[I];
    r[j] = squeezeBit<I>(a) | squeezeBit<I>(b) << 32;
  }
}
static u64 joinSize(const u64* P, const u64* Q, int m, int i) {
  if (m < 6) return __builtin_popcountll(P[0] & (Q[0] >> (1u << i)) & KEEP[i]);
  const size_t w = (size_t)1 << (m - 6);
  switch (i) {
    case 0: return sizeLow<0>(P, Q, w);
    case 1: return sizeLow<1>(P, Q, w);
    case 2: return sizeLow<2>(P, Q, w);
    case 3: return sizeLow<3>(P, Q, w);
    case 4: return sizeLow<4>(P, Q, w);
    case 5: return sizeLow<5>(P, Q, w);
  }
  const size_t g = (size_t)1 << (i - 6);
  u64 n = 0;
  for (size_t j = 0; j < 2 * w; j += 2 * g)
    for (size_t k = 0; k < g; k++) n += __builtin_popcountll(P[j + k] & Q[j + g + k]);
  return n;
}
static void joinWrite(const u64* P, const u64* Q, u64* r, int m, int i) {
  if (m < 6) {
    const u64 v = P[0] & (Q[0] >> (1u << i)) & KEEP[i];
    switch (i) {
      case 0: r[0] = squeezeBit<0>(v); break;
      case 1: r[0] = squeezeBit<1>(v); break;
      case 2: r[0] = squeezeBit<2>(v); break;
      case 3: r[0] = squeezeBit<3>(v); break;
      case 4: r[0] = squeezeBit<4>(v); break;
      default: r[0] = squeezeBit<5>(v);
    }
    return;
  }
  const size_t w = (size_t)1 << (m - 6);
  switch (i) {
    case 0: return joinLow<0>(P, Q, r, w);
    case 1: return joinLow<1>(P, Q, r, w);
    case 2: return joinLow<2>(P, Q, r, w);
    case 3: return joinLow<3>(P, Q, r, w);
    case 4: return joinLow<4>(P, Q, r, w);
    case 5: return joinLow<5>(P, Q, r, w);
  }
  const size_t g = (size_t)1 << (i - 6);
  size_t o = 0;
  for (size_t j = 0; j < 2 * w; j += 2 * g)
    for (size_t k = 0; k < g; k++) r[o++] = P[j + k] & Q[j + g + k];
}

struct PairSearch {
  vector<u64> A[13], B[13];
  u8 pl[13][24];  // free places at each depth
  Match M;
  int p = 0;
  const Bits* U = nullptr;
  u64 nodes = 0, limit = 0, wrongSign = 0, found = 0, entered[13] = {};
  std::function<bool(const Match&)> onBad;  // return true to stop
  PairSearch() {
    for (int k = 0; k <= 12; k++) A[k].assign(std::max<size_t>(1, ((size_t)1 << (24 - 2 * k)) >> 6), 0), B[k] = A[k];
  }
  bool leaf() {
    const int s = labelSign(M.x, M.y);
    if (!((s == p && (A[12][0] & 1)) || (s != p && (B[12][0] & 1)))) {
      wrongSign++;
      return false;
    }
    vector<u32> L;
    legalSets(M, p, L);
    REQ(L.size() == 2048, "%zu legal sets", L.size());
    if (U)
      for (u32 S : L) REQ(has(*U, S), "the search reports a pairing that has a legal set within reach");
    found++;
    return onBad ? onBad(M) : true;
  }
  int run(int k) {  // 0: no bad pairing below, 1: stopped at one, 2: node limit
    entered[k]++;
    if (k == 12) return leaf();
    const int n = 24 - 2 * k, m = n - 2;  // places before and after this pair; x = place n - 1
    const u64 need = k < 11 ? 1ull << (10 - k) : 0;
    u64 a1, a0, b1, b0;
    const u64 *Ax, *An, *Bx, *Bn;
    if (n > 6) {
      const size_t h = (size_t)1 << (n - 1 - 6);
      An = A[k].data(), Ax = An + h, Bn = B[k].data(), Bx = Bn + h;
    } else {
      const int h = 1 << (n - 1);
      const u64 lo = (1ull << h) - 1;
      a0 = A[k][0] & lo, a1 = A[k][0] >> h & lo, b0 = B[k][0] & lo, b1 = B[k][0] >> h & lo;
      Ax = &a1, An = &a0, Bx = &b1, Bn = &b0;
    }
    M.x[k] = pl[k][n - 1];
    for (int i = 0; i < n - 1; i++) {
      if (++nodes > limit && limit) return 2;
      const u64 na = joinSize(Ax, Bn, m, i);
      if (na < need) continue;
      const u64 nb = joinSize(Bx, An, m, i);
      if (nb < need || (!na && !nb)) continue;
      joinWrite(Ax, Bn, A[k + 1].data(), m, i);
      joinWrite(Bx, An, B[k + 1].data(), m, i);
      M.y[k] = pl[k][i];
      for (int j = 0, q = 0; j < n - 1; j++)
        if (j != i) pl[k + 1][q++] = pl[k][j];
      if (int r = run(k + 1)) return r;
    }
    return 0;
  }
  // u: sets that are not reached (only 12-sets), all12: every 12-set.  order: the places in the order in which the masks are read (any order is right).
  int search(const Bits& u, const Bits& all12, int parity, u64 nodeLimit = 0) {
    U = &u, p = parity, limit = nodeLimit, nodes = wrongSign = found = 0;
    std::fill(entered, entered + 13, 0);
    std::copy(u.begin(), u.end(), A[0].begin());
    std::copy(all12.begin(), all12.end(), B[0].begin());
    for (int i = 0; i < 24; i++) pl[0][i] = i;
    return run(0);
  }
};
static Bits allTwelveSets() {
  Bits b(BITW, 0);
  for (u32 s = 0; s <= FULL; s++)
    if (__builtin_popcount(s) == 12) put(b, s);
  return b;
}
}  // namespace zr
