// index.h -- dense index of the even matchings and the transform kernel.
//
// A matching pi is read in a "system" ord (an even ordering of the 12 low slots in three quads): v[i] = pi[ord[i]].
//   address = ((I0 * 70 + rel) * 24 + s0) * 24 + s1) * 12 + s2/2
// I0 = rank of the set {v0..v3} among the 495 4-sets, rel = rank of {v4..v7} among the 70 4-sets disjoint from it, s0, s1, s2 = lexicographic
// ranks of the orders inside the quads.  s2 and s2^1 have opposite parity, so the evenness of pi fixes the last bit of s2.
// (I0, rel) = "P block" (34,650 of them, 6,912 bits = 108 words each); a full row has 12!/2 = 239,500,800 bits = 29.9 MB.
#pragma once
#include <arm_neon.h>
#include "model.h"
static const int NP = 34650, NIN = 6912, WPP = 108;
static const size_t ROWW = (size_t)NP * WPP, ROWB = ROWW * 8;
static const int NSYS = 2;  // 0: quads E, top, bottom (kept by the moves on the U/D axis; also used for storage), 1: quads E, M, S (kept by all half turns)

struct Index {
  u16 T16[65536];  // four nibbles -> set rank << 5 | order rank
  u8 T2[65536];    // four nibbles -> order rank / 2
  u8 REL[512 * 512];
  int setMask[495], setRank[4096];
  u8 perm4[24][4], par4[24], mul4[24][24], rank4[256];
  alignas(16) u8 vals[NP][16];  // sorted values of the three sets, concatenated
  alignas(16) u8 pos[NP][16];   // inverse of vals
  u8 parP[NP];
  alignas(16) u8 shuf[2][NIN][16], ishuf[2][NIN][16];  // v = vals[P] . shuf[parP][inner]
  P12 ord[NSYS], iord[NSYS];
};
static Index* IX;

static void buildIndex() {
  IX = (Index*)aligned_alloc(16384, (sizeof(Index) + 16383) / 16384 * 16384);
  Index& X = *IX;
  memset((void*)&X, 0, sizeof X);
  memset(X.T16, 0xff, sizeof X.T16);
  memset(X.setRank, -1, sizeof X.setRank);
  int n = 0;
  for (int m = 0; m < 4096; m++)
    if (__builtin_popcount(m) == 4) {
      X.setMask[n] = m;
      X.setRank[m] = n++;
    }
  CHECK(n == 495, "sets");
  int p[4] = {0, 1, 2, 3}, k = 0;
  do {
    int s = 0, key = 0;
    for (int i = 0; i < 4; i++) {
      X.perm4[k][i] = p[i];
      key |= p[i] << (2 * i);
      for (int j = 0; j < i; j++) s ^= p[j] > p[i];
    }
    X.par4[k] = s;
    X.rank4[key] = k++;
  } while (std::next_permutation(p, p + 4));
  CHECK(k == 24, "orders");
  for (int a = 0; a < 24; a++)
    for (int b = 0; b < 24; b++) {
      int key = 0;
      for (int i = 0; i < 4; i++) key |= X.perm4[a][X.perm4[b][i]] << (2 * i);
      X.mul4[a][b] = X.rank4[key];  // (a . b)(i) = a[b[i]]
    }
  for (int a = 0; a < 24; a += 2) CHECK(X.par4[a] != X.par4[a + 1], "neighbouring orders must differ in parity");
  for (int s = 0; s < 495; s++) {
    int v[4], c = 0;
    for (int i = 0; i < 12; i++)
      if (X.setMask[s] >> i & 1) v[c++] = i;
    for (int q = 0; q < 24; q++) {
      int key = 0;
      for (int i = 0; i < 4; i++) key |= v[X.perm4[q][i]] << (4 * i);
      X.T16[key] = s << 5 | q;
      X.T2[key] = q >> 1;
    }
  }
  int np = 0;
  for (int a = 0; a < 495; a++) {
    int r = 0;
    for (int b = 0; b < 495; b++)
      if (!(X.setMask[a] & X.setMask[b])) {
        int P = a * 70 + r;
        X.REL[a * 512 + b] = r++;
        int set[3] = {X.setMask[a], X.setMask[b], 4095 ^ X.setMask[a] ^ X.setMask[b]}, c = 0;
        P12 seq;
        for (int j = 0; j < 3; j++)
          for (int i = 0; i < 12; i++)
            if (set[j] >> i & 1) seq[c++] = i;
        for (int i = 0; i < 12; i++) {
          X.vals[P][i] = seq[i];
          X.pos[P][seq[i]] = i;
        }
        for (int i = 12; i < 16; i++) X.vals[P][i] = X.pos[P][i] = i;
        X.parP[P] = parityOf(seq);
        np++;
      }
    CHECK(r == 70, "disjoint sets");
  }
  CHECK(np == NP, "P blocks");
  for (int pp = 0; pp < 2; pp++)
    for (int a = 0; a < 24; a++)
      for (int b = 0; b < 24; b++)
        for (int s = 0; s < 12; s++) {
          int q = 2 * s;
          if (X.par4[a] ^ X.par4[b] ^ X.par4[q] ^ pp) q++;
          int in = (a * 24 + b) * 12 + s;
          for (int i = 0; i < 4; i++) {
            X.shuf[pp][in][i] = X.perm4[a][i];
            X.shuf[pp][in][4 + i] = 4 + X.perm4[b][i];
            X.shuf[pp][in][8 + i] = 8 + X.perm4[q][i];
            X.shuf[pp][in][12 + i] = 12 + i;
          }
          for (int i = 0; i < 16; i++) X.ishuf[pp][in][X.shuf[pp][in][i]] = i;
        }
  X.ord[0] = idP();                                    // FL FR BL BR | UF UL UB UR | DF DL DB DR
  X.ord[1] = P12{0, 1, 2, 3, 4, 6, 8, 10, 5, 7, 9, 11};  // FL FR BL BR | UF UB DF DB | UL UR DL DR
  for (int s = 0; s < NSYS; s++) {
    if (parityOf(X.ord[s])) std::swap(X.ord[s][10], X.ord[s][11]);
    X.iord[s] = invP(X.ord[s]);
  }
}
// ---- slow reference versions, straight from the definition (used by the tests and for single states)
static u32 slowRank(const P12& pi, int sys) {
  const Index& X = *IX;
  int v[12];
  for (int i = 0; i < 12; i++) v[i] = pi[X.ord[sys][i]];
  auto setOf = [&](int o) { return 1 << v[o] | 1 << v[o + 1] | 1 << v[o + 2] | 1 << v[o + 3]; };
  auto orderOf = [&](int o) {  // lexicographic rank of the order pattern
    int r = 0;
    static const int f[4] = {6, 2, 1, 0};
    for (int i = 0; i < 4; i++) {
      int less = 0;
      for (int j = i + 1; j < 4; j++) less += v[o + j] < v[o + i];
      r += less * f[i];
    }
    return r;
  };
  int m0 = setOf(0), m1 = setOf(4), i0 = 0, rel = 0;
  for (int m = 0; m < m0; m++) i0 += __builtin_popcount(m) == 4;
  for (int m = 0; m < m1; m++) rel += __builtin_popcount(m) == 4 && !(m & m0);
  return (((u32)(i0 * 70 + rel) * 24 + orderOf(0)) * 24 + orderOf(4)) * 12 + orderOf(8) / 2;
}
static P12 unrank(u32 a, int sys) {
  const Index& X = *IX;
  int P = a / NIN, in = a % NIN;
  P12 pi;
  for (int i = 0; i < 12; i++) pi[X.ord[sys][i]] = X.vals[P][X.shuf[X.parP[P]][in][i]];
  return pi;
}

// ---- the kernel: images of many matchings of one P block under one transform
struct Ker {
  bool inv;
  uint8x16_t a;  // A (direct) or B . ord (inverse)
  u8* tab;       // 2 * NIN * 16 bytes, owned by the thread
};
static const size_t TABB = 2ull * NIN * 16;
static void buildKer(Ker& K, const Tr& T, int from, int to) {
  const Index& X = *IX;
  K.inv = T.inv;
  alignas(16) u8 t[16], s[16];
  for (int i = 12; i < 16; i++) t[i] = s[i] = i;
  if (!T.inv) {  // v'[i] = A[vals[shuf[iord[B[ord'[i]]]]]]
    for (int i = 0; i < 12; i++) {
      s[i] = X.iord[from][T.B[X.ord[to][i]]];
      t[i] = T.A[i];
    }
    uint8x16_t S = vld1q_u8(s);
    for (int q = 0; q < 2; q++)
      for (int i = 0; i < NIN; i++) vst1q_u8(K.tab + ((size_t)(q * NIN + i) << 4), vqtbl1q_u8(vld1q_u8(X.shuf[q][i]), S));
  } else {  // v'[i] = A[ord[ishuf[pos[B[ord'[i]]]]]]
    for (int i = 0; i < 12; i++) {
      s[i] = T.A[X.ord[from][i]];
      t[i] = T.B[X.ord[to][i]];
    }
    uint8x16_t S = vld1q_u8(s);
    for (int q = 0; q < 2; q++)
      for (int i = 0; i < NIN; i++) vst1q_u8(K.tab + ((size_t)(q * NIN + i) << 4), vqtbl1q_u8(S, vld1q_u8(X.ishuf[q][i])));
  }
  K.a = vld1q_u8(t);
}
static inline u32 addrOfKey(u64 k) {
  const Index& X = *IX;
  u32 t0 = X.T16[k & 0xffff], t1 = X.T16[k >> 16 & 0xffff], s2 = X.T2[k >> 32 & 0xffff], i0 = t0 >> 5;
  return i0 * (70 * NIN) + X.REL[i0 << 9 | t1 >> 5] * (u32)NIN + (t0 & 31) * 288 + (t1 & 31) * 12 + s2;
}
// packed values (4 bits each) of the images of n matchings (P, in[0..n-1])
static inline void keysOf(const Ker& K, int P, const u16* in, int n, u64* out) {
  const Index& X = *IX;
  const u8* tb = K.tab + (size_t)X.parP[P] * NIN * 16;
  if (!K.inv) {
    uint8x16_t AV = vqtbl1q_u8(K.a, vld1q_u8(X.vals[P]));
    for (int i = 0; i < n; i++) {
      uint16x8_t w = vreinterpretq_u16_u8(vqtbl1q_u8(AV, vld1q_u8(tb + ((size_t)in[i] << 4))));
      vst1_u8((u8*)(out + i), vmovn_u16(vsraq_n_u16(w, w, 4)));
    }
  } else {
    uint8x16_t PB = vqtbl1q_u8(vld1q_u8(X.pos[P]), K.a);
    for (int i = 0; i < n; i++) {
      uint16x8_t w = vreinterpretq_u16_u8(vqtbl1q_u8(vld1q_u8(tb + ((size_t)in[i] << 4)), PB));
      vst1_u8((u8*)(out + i), vmovn_u16(vsraq_n_u16(w, w, 4)));
    }
  }
}
static inline int listBlock(const u64* w, u16* out, u64 flip) {  // numbers of the set bits of one P block (of the clear bits if flip = ~0)
  int n = 0;
  for (int i = 0; i < WPP; i++)
    for (u64 z = __atomic_load_n(w + i, __ATOMIC_RELAXED) ^ flip; z; z &= z - 1) out[n++] = i * 64 + __builtin_ctzll(z);
  return n;
}
