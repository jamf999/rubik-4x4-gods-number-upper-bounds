// pairfast.h -- the same search as PairSearch (pairing.h), node for node, for sets U that are closed under the complement (exchange of all 12 names, always legal).
//
// Notation of pairing.h: after k pairs, F = the n = 24 - 2k free places, families A (even number of y's) and B (odd number).  x = last free place, G = F - x - y.
//   EVEN k: A and B are closed under T -> F - T (k = 0: U and all 12-sets; the step below keeps it).  The children for {x, y} are
//        A'(T) = A(T+x) & B(T+y),  B'(T) = B(T+x) & A(T+y),  and  B'(G-T) = B(G-T+x) & A(G-T+y) = B(T+y) & A(T+x) = A'(T).          (1)
//        So |A'| = |B'|, and B' is A' read backwards (index -> complement of the index).
//   ODD k: B(T) = A(F-T).  A'(T) = A(T+x) & B(T+y): A'(G-T) = A(G-T+x) & B(G-T+y) = B(T+y) & A(T+x) = A'(T), the same for B'.        (2)
//        So A' and B' are closed under the complement, and half of T (those without the last place of G) decides the size.
// Kept per node:  even k:  X = A on the sets with x (x left out of the index), Y = B on the sets without x.      A' = X(T) & Y(T+y).
//                 odd k:   P = A on the sets with x, Q = B on the sets without x = P backwards;                  A' = P(T) & Q(T+y)
//                          and, only when some A' is large enough,  Q2 = A on the sets without x, P2 = B with x = Q2 backwards;   B' = P2(T) & Q2(T+y).
// The cuts are those of pairing.h (|A'|, |B'| >= 2^(10-k)), in the same order, so the nodes entered at every depth must be equal (tested, prove.cpp).
// At depth 7 PairSearch::run takes over.
#pragma once
#include <arm_neon.h>
#include "pairing.h"
namespace zr {
// contiguous result words [lo, hi) of the join over m places (y = place i of m + 1); f(source word, number of words, result word) for i >= 6
template<class F> static inline void joinRuns(size_t lo, size_t hi, size_t g, F f) {
  for (size_t r = lo; r < hi;) {
    const size_t k = r & (g - 1), len = std::min(g - k, hi - r);
    f(((r - k) << 1) + k, len, r);
    r += len;
  }
}
static inline u64 sumBytes(uint8x16_t v) { return vaddlvq_u8(v); }
// number of T in the result words [lo, hi) with P(T) and Q(T + y); stops as soon as `enough` is reached.  hi - lo is a power of two >= 1.
static u64 fastSize(const u64* P, const u64* Q, size_t lo, size_t hi, int i, u64 enough) {
  u64 n = 0;
  if (i < 6) {
    const uint64x2_t mask = vdupq_n_u64(KEEP[i]);
    const int64x2_t sh = vdupq_n_s64(-(1 << i));
    size_t j = 2 * lo;
    const size_t e = 2 * hi;
    while (j < e) {
      const size_t stop = std::min(e, j + 32);
      uint8x16_t acc = vdupq_n_u8(0);
      for (; j < stop; j += 2) acc = vaddq_u8(acc, vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vandq_u64(vld1q_u64(P + j), vshlq_u64(vld1q_u64(Q + j), sh)), mask))));
      n += sumBytes(acc);
      if (n >= enough) return n;
    }
    return n;
  }
  const size_t g = (size_t)1 << (i - 6);
  if (g == 1) {
    size_t r = lo;
    for (; r + 2 <= hi;) {
      const size_t stop = std::min(hi & ~(size_t)1, r + 32);
      uint8x16_t acc = vdupq_n_u8(0);
      for (; r + 2 <= stop; r += 2) acc = vaddq_u8(acc, vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vld2q_u64(P + 2 * r).val[0], vld2q_u64(Q + 2 * r).val[1]))));
      n += sumBytes(acc);
      if (n >= enough) return n;
    }
    for (; r < hi; r++) n += __builtin_popcountll(P[2 * r] & Q[2 * r + 1]);
    return n;
  }
  bool full = false;
  joinRuns(lo, hi, g, [&](size_t s, size_t len, size_t) {
    if (full) return;
    if (len == 1) {
      n += __builtin_popcountll(P[s] & Q[s + g]);
      return;
    }
    for (size_t k = 0; k < len;) {
      const size_t stop = std::min(len, k + 32);
      uint8x16_t acc = vdupq_n_u8(0);
      for (; k < stop; k += 2) acc = vaddq_u8(acc, vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vld1q_u64(P + s + k), vld1q_u64(Q + s + g + k)))));
      n += sumBytes(acc);
      if (n >= enough) {
        full = true;
        return;
      }
    }
  });
  return n;
}
// two result words from four masked source words: index bit i (< 6) is 0 in all of them and is taken out
static inline uint64x2_t squeeze4(uint64x2_t a, uint64x2_t b, int i) {
  if (i == 5) return vreinterpretq_u64_u32(vuzp1q_u32(vreinterpretq_u32_u64(a), vreinterpretq_u32_u64(b)));
  if (i == 4) return vreinterpretq_u64_u16(vuzp1q_u16(vreinterpretq_u16_u64(a), vreinterpretq_u16_u64(b)));
  uint8x16_t u = vreinterpretq_u8_u64(a), v = vreinterpretq_u8_u64(b);
  if (i < 3) {  // inside a byte: collect the four bits in the low half, then join the halves of neighbouring bytes
    if (i == 0) u = vandq_u8(vorrq_u8(u, vshrq_n_u8(u, 1)), vdupq_n_u8(0x33)), v = vandq_u8(vorrq_u8(v, vshrq_n_u8(v, 1)), vdupq_n_u8(0x33));
    if (i <= 1) u = vandq_u8(vorrq_u8(u, vshrq_n_u8(u, 2)), vdupq_n_u8(0x0f)), v = vandq_u8(vorrq_u8(v, vshrq_n_u8(v, 2)), vdupq_n_u8(0x0f));
    const uint8x16_t e = vuzp1q_u8(u, v), o = vuzp2q_u8(u, v);
    return vreinterpretq_u64_u8(vorrq_u8(e, vshlq_n_u8(o, 4)));  // i = 0, 1, 2 leave 4 bits per byte: even byte = low half, odd byte = high half
  }
  return vreinterpretq_u64_u8(vuzp1q_u8(u, v));
}
template<int I> static void writeLow(const u64* P, const u64* Q, u64* r, size_t lo, size_t hi) {
  const uint64x2_t mask = vdupq_n_u64(KEEP[I]);
  const int64x2_t sh = vdupq_n_s64(-(1 << I));
  size_t j = lo;
  for (; j + 2 <= hi; j += 2) {
    const uint64x2_t a = vandq_u64(vandq_u64(vld1q_u64(P + 2 * j), vshlq_u64(vld1q_u64(Q + 2 * j), sh)), mask);
    const uint64x2_t b = vandq_u64(vandq_u64(vld1q_u64(P + 2 * j + 2), vshlq_u64(vld1q_u64(Q + 2 * j + 2), sh)), mask);
    vst1q_u64(r + (j - lo), squeeze4(a, b, I));
  }
  for (; j < hi; j++) r[j - lo] = squeezeBit<I>(P[2 * j] & (Q[2 * j] >> (1u << I)) & KEEP[I]) | squeezeBit<I>(P[2 * j + 1] & (Q[2 * j + 1] >> (1u << I)) & KEEP[I]) << 32;
}
// writes the result words [lo, hi) to r[0..]
static void fastWrite(const u64* P, const u64* Q, u64* r, size_t lo, size_t hi, int i) {
  switch (i) {
    case 0: return writeLow<0>(P, Q, r, lo, hi);
    case 1: return writeLow<1>(P, Q, r, lo, hi);
    case 2: return writeLow<2>(P, Q, r, lo, hi);
    case 3: return writeLow<3>(P, Q, r, lo, hi);
    case 4: return writeLow<4>(P, Q, r, lo, hi);
    case 5: return writeLow<5>(P, Q, r, lo, hi);
  }
  const size_t g = (size_t)1 << (i - 6);
  if (g == 1) {
    size_t o = lo;
    for (; o + 2 <= hi; o += 2) vst1q_u64(r + (o - lo), vandq_u64(vld2q_u64(P + 2 * o).val[0], vld2q_u64(Q + 2 * o).val[1]));
    for (; o < hi; o++) r[o - lo] = P[2 * o] & Q[2 * o + 1];
    return;
  }
  joinRuns(lo, hi, g, [&](size_t s, size_t len, size_t o) {
    size_t k = 0;
    for (; k + 2 <= len; k += 2) vst1q_u64(r + (o - lo + k), vandq_u64(vld1q_u64(P + s + k), vld1q_u64(Q + s + g + k)));
    for (; k < len; k++) r[o - lo + k] = P[s + k] & Q[s + g + k];
  });
}
static inline void backwards(const u64* a, u64* b, size_t w) {  // b(T) = a(complement of T)
  for (size_t j = 0; j < w; j++) b[w - 1 - j] = __builtin_bitreverse64(a[j]);
}

struct FastSearch {
  static const int HAND = 7;  // the simple search takes over here
  PairSearch base;            // depths HAND .. 12, leaf, statistics
  vector<u64> X[8], Y[8], P[8], Q[8], P2[8], Q2[8];
  FastSearch() {
    for (int k = 0; k < HAND; k++) {
      const size_t w = ((size_t)1 << (24 - 2 * k - 1)) >> 6;
      if (k % 2 == 0) X[k].assign(w, 0), Y[k].assign(w, 0);
      else P[k].assign(w, 0), Q[k].assign(w, 0), P2[k].assign(w, 0), Q2[k].assign(w, 0);
    }
  }
  void child(int k, int i) {  // names of the places after pair {last, i}
    const int n = 24 - 2 * k;
    const u8* a = base.pl[k];
    u8* b = base.pl[k + 1];
    base.M.x[k] = a[n - 1], base.M.y[k] = a[i];
    for (int j = 0, q = 0; j < n - 1; j++)
      if (j != i) b[q++] = a[j];
  }
  bool tick() { return ++base.nodes > base.limit && base.limit; }
  int even(int k) {  // k = 0, 2, 4, 6
    base.entered[k]++;
    const int n = 24 - 2 * k, m = n - 2;
    const size_t w = ((size_t)1 << m) >> 6;  // words of a family over m places
    const u64 need = 1ull << (10 - k);
    const u64 *x = X[k].data(), *y = Y[k].data();
    for (int i = 0; i < n - 1; i++) {
      if (tick()) return 2;
      if (k + 1 == HAND) {
        if (fastSize(x, y, 0, w, i, need) < need) continue;
        fastWrite(x, y, base.A[HAND].data(), 0, w, i);
        backwards(base.A[HAND].data(), base.B[HAND].data(), w);
        child(k, i);
        if (int r = base.run(HAND)) return r;
        continue;
      }
      if (fastSize(x, y, 0, w, i, need) < need) continue;
      child(k, i);
      if (int r = odd(k + 1, i)) return r;
    }
    return 0;
  }
  int odd(int k, int from) {  // k = 1, 3, 5; the node comes from pair {last, from} of the even node k - 1
    base.entered[k]++;
    const int n = 24 - 2 * k;
    const size_t h = ((size_t)1 << (n - 1)) >> 6, w = h / 2;  // words of P; words of a family over m places
    const u64 halfNeed = (1ull << (10 - k)) / 2;
    const u64 *x = X[k - 1].data(), *y = Y[k - 1].data();
    fastWrite(x, y, P[k].data(), h, 2 * h, from);
    backwards(P[k].data(), Q[k].data(), h);
    bool second = false;
    for (int i = 0; i < n - 1; i++) {
      if (tick()) return 2;
      if (fastSize(P[k].data(), Q[k].data(), 0, w / 2, i, halfNeed) < halfNeed) continue;
      if (!second) {
        fastWrite(x, y, Q2[k].data(), 0, h, from);
        backwards(Q2[k].data(), P2[k].data(), h);
        second = true;
      }
      if (fastSize(P2[k].data(), Q2[k].data(), 0, w / 2, i, halfNeed) < halfNeed) continue;
      fastWrite(P[k].data(), Q[k].data(), X[k + 1].data(), w / 2, w, i);
      fastWrite(P2[k].data(), Q2[k].data(), Y[k + 1].data(), 0, w / 2, i);
      child(k, i);
      if (int r = even(k + 1)) return r;
    }
    return 0;
  }
  int search(const Bits& u, const Bits& all12, int parity, u64 nodeLimit = 0) {
    for (size_t j = 0; j < BITW; j++) REQ(u[BITW - 1 - j] == __builtin_bitreverse64(u[j]), "the set is not closed under the complement");
    base.U = &u, base.p = parity, base.limit = nodeLimit, base.nodes = base.wrongSign = base.found = 0;
    std::fill(base.entered, base.entered + 13, 0);
    std::copy(u.begin() + BITW / 2, u.end(), X[0].begin());
    std::copy(all12.begin(), all12.begin() + BITW / 2, Y[0].begin());
    for (int i = 0; i < 24; i++) base.pl[0][i] = i;
    return even(0);
  }
};
}  // namespace zr
