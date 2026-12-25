// stage3.h -- merged stage 3 for single positions.  Frame: the special pair on the z axis (one of the 12 patterns), the two other pairs on the x and y axes,
// every edge has one wing on a LOW place and the other on a HIGH place.  Moves: the 20 unit moves of H2 (half turns of every layer, quarter turns of the
// outer layers of x and y).
//   pi[i] = j : the mate of the wing on LOW place i is on HIGH place 12 + j.   Goal: identity.
//   centres   : on each axis the spots with the colour that a fixed proper colour scheme puts on the negative face; an even number of axes may be exchanged.
//   b         : parity of the edges + parity of the corners, seen from that scheme.   Goal 0 (else the 3x3x3 position could not be solved).
// Iterative deepening with two exact distance tables: of pi alone (12!/2 even permutations) and of the centres with b alone.
#pragma once
#include "pos.h"
#include <arm_neon.h>
static const u32 NEV = 239500800u;            // 12!/2
static inline u32 rankEven(const u8* p) { u32 r = 0, used = 0; for (int i = 0; i < 10; i++) { const u32 v = p[i]; r = r * (12 - i) + v - __builtin_popcount(used & ((1u << v) - 1)); used |= 1u << v; } return r; }
static inline void unrankEven(u32 r, u8* p) {
  int d[10];
  for (int i = 9; i >= 0; i--) d[i] = r % (12 - i), r /= 12 - i;
  u32 fre = 0xfff;
  int inv = 0;
  for (int i = 0; i < 10; i++) { u32 m = fre; for (int k = 0; k < d[i]; k++) m &= m - 1; p[i] = __builtin_ctz(m), fre &= ~(m & -m), inv ^= d[i] & 1; }
  p[10] = __builtin_ctz(fre), p[11] = 31 - __builtin_clz(fre);
  if (inv) std::swap(p[10], p[11]);             // d[i] = later smaller letters, so inv = parity of the first ten rows of inversions
}
static vector<u8> piDist, cenDist;
static int H2M[20];
static u8 hiP[20][16], loInv[20][16];
static int cen70[256], cenF[256], cenMv[20][3][70], cenDb[20];
static vector<u32> set70;
static inline int cenId(int x, int y, int f, int b) { return ((x * 70 + y) * 12 + f) * 2 + b; }
static void buildStage3(const string& cache) {
  int n = 0;
  for (int u = 0; u < 36; u++) if (h2Unit(MV[u])) {
    H2M[n] = u;
    u8 L[12], H[12];
    for (int i = 0; i < 12; i++) { REQ(MV[u].w[i] < 12 && MV[u].w[i + 12] >= 12, "LOW is not kept"); L[i] = MV[u].w[i], H[i] = MV[u].w[i + 12] - 12; }
    for (int i = 0; i < 16; i++) hiP[n][i] = loInv[n][i] = i;
    for (int i = 0; i < 12; i++) hiP[n][i] = H[i], loInv[n][L[i]] = i;
    cenDb[n] = permParity(L, 12) ^ MV[u].kodd;
    n++;
  }
  REQ(n == 20, "20 moves");
  for (int v = 0; v < 256; v++) { cen70[v] = cenF[v] = -1; if (__builtin_popcount(v) == 4) cen70[v] = set70.size(), set70.push_back(v); }
  for (int i = 0; i < 12; i++) cenF[P12z[i] >> 16] = i;
  for (int m = 0; m < 20; m++) {
    for (int i = 0; i < 70; i++) cenMv[m][0][i] = cen70[MX[H2M[m]](set70[i])], cenMv[m][1][i] = cen70[MX[H2M[m]](set70[i] << 8) >> 8];
    for (int i = 0; i < 12; i++) cenMv[m][2][i] = cenF[MX[H2M[m]](P12z[i]) >> 16];
  }
  cenDist.assign(117600, 255);
  vector<int> q;
  for (int e = 0; e < 4; e++) { const int ex = e & 1, ey = e >> 1, ez = ex ^ ey; const int g = cenId(cen70[ex ? 0xf0 : 0x0f], cen70[ey ? 0xf0 : 0x0f], cenF[ez ? 0xf0 : 0x0f], 0); cenDist[g] = 0, q.push_back(g); }
  for (size_t i = 0; i < q.size(); i++) { const int c = q[i], b = c & 1, f = c / 2 % 12, y = c / 24 % 70, x = c / 1680; for (int m = 0; m < 20; m++) { const int d = cenId(cenMv[m][0][x], cenMv[m][1][y], cenMv[m][2][f], b ^ cenDb[m]); if (cenDist[d] == 255) cenDist[d] = cenDist[c] + 1, q.push_back(d); } }
  REQ(q.size() == 117600, "centre configurations reached: %zu", q.size());
  printf("stage 3: 117600 centre configurations, farthest %d from the 4 goals\n", cenDist[q.back()]);
  for (u32 r : {0u, 1u, 12345678u, NEV - 1}) { u8 p[12]; unrankEven(r, p); REQ(rankEven(p) == r && !permParity(p, 12), "ranks"); }
  piDist.assign(NEV, 255);
  if (FILE* f = fopen(cache.c_str(), "rb")) { REQ(fread(piDist.data(), 1, NEV, f) == NEV, "cache"); fclose(f); printf("stage 3: pairing distances read from %s\n", cache.c_str()); return; }
  u8 id[12];
  for (int i = 0; i < 12; i++) id[i] = i;
  piDist[rankEven(id)] = 0;
  u64 left = NEV - 1, last = 1;
  printf("stage 3: pairings at distance 0.. from the identity: 1");
  for (int d = 0; left; d++) {
    REQ(d < 20, "pairings are not all reached");
    std::atomic<u64> cnt(0);
    const bool fwd = last < NEV / 10;             // from the last layer outwards, or from the unreached ones back to it
    parallel(NEV / 4096 + 1, 4, [&](size_t blk, int) {
      u64 c = 0;
      for (u32 r = blk * 4096, e = std::min<u64>(NEV, (blk + 1) * 4096); r < e; r++) {
        if (piDist[r] != (fwd ? d : 255)) continue;
        u8 p[16], v[16];
        unrankEven(r, p);
        const uint8x16_t P = vld1q_u8(p);
        for (int m = 0; m < 20; m++) {
          vst1q_u8(v, vqtbl1q_u8(vld1q_u8(hiP[m]), vqtbl1q_u8(P, vld1q_u8(loInv[m]))));
          u8& t = piDist[rankEven(v)];
          if (fwd) { u8 un = 255; if (__atomic_compare_exchange_n(&t, &un, (u8)(d + 1), false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) c++; }
          else if (__atomic_load_n(&t, __ATOMIC_RELAXED) == d) { __atomic_store_n(&piDist[r], (u8)(d + 1), __ATOMIC_RELAXED), c++; break; }
        }
      }
      cnt += c;
    });
    last = cnt, left -= last;
    printf(" %llu", last);
  }
  printf("   %.0f s\n", secs());
  FILE* f = fopen(cache.c_str(), "wb");
  REQ(f && fwrite(piDist.data(), 1, NEV, f) == NEV, "cannot write the cache");
  fclose(f);
}
struct S3 { uint8x16_t pi; u8 x, y, f, b; };
struct Solver3 {
  u64 nodes = 0;
  vector<int> path;
  static int h(const S3& s) { u8 p[16]; vst1q_u8(p, s.pi); return std::max(piDist[rankEven(p)], cenDist[cenId(s.x, s.y, s.f, s.b)]); }
  static S3 step(const S3& s, int m) { return {vqtbl1q_u8(vld1q_u8(hiP[m]), vqtbl1q_u8(s.pi, vld1q_u8(loInv[m]))), (u8)cenMv[m][0][s.x], (u8)cenMv[m][1][s.y], (u8)cenMv[m][2][s.f], (u8)(s.b ^ cenDb[m])}; }
  bool go(const S3& s, int left, int ax, int lay) {
    nodes++;
    if (left == 0) return true;                   // h <= 0: identity and a goal
    for (int m = 0; m < 20; m++) {
      const Mv& u = MV[H2M[m]];
      if (u.ax == ax && u.lay <= lay) continue;
      const S3 t = step(s, m);
      if (cenDist[cenId(t.x, t.y, t.f, t.b)] > left - 1 || h(t) > left - 1) continue;
      path.push_back(H2M[m]);
      if (go(t, left - 1, u.ax, u.lay)) return true;
      path.pop_back();
    }
    return false;
  }
};
// Q: a position in the frame of the head of this file.  Returns a word of at most maxLen moves (in that frame) that makes it a 3x3x3 position.
static vector<int> solveStage3(const Pos& Q, int maxLen, u64* nodes = nullptr) {
  int onAx[3] = {-1, -1, -1};                     // home axis of the pair on each axis
  for (int k = 0; k < 3; k++) { const int a = axisOf(colourMask(Q, 2 * k) | colourMask(Q, 2 * k + 1)); REQ(a >= 0, "stage 3: a pair is not on an axis"); onAx[a] = k; }
  int r = -1;                                     // a rotation that carries the solved cube to a scheme with these pairs on these axes
  for (int g = 0; g < 48 && r < 0; g++) if (SG[g].det == 1) { bool ok = true; for (int a = 0; a < 3; a++) ok &= linD(SG[g].L, 2 * onAx[a]) / 2 == a; if (ok) r = g; }
  REQ(r >= 0, "stage 3: scheme");
  u32 neg[3];
  for (int d = 0; d < 6; d++) { const int e = linD(SG[r].L, d); if (!(e & 1)) neg[e / 2] = colourMask(Q, d) >> (8 * (e / 2)); }
  S3 s;
  u8 pi[16], sig[12], kap[8], re[12];
  for (int i = 0; i < 16; i++) pi[i] = i;
  for (int j = 0; j < 12; j++) {
    int a = wingAt(Q, j), b = wingAt(Q, j + 12);
    REQ((a < 12) != (b < 12), "stage 3: an edge has both wings on the same side");
    if (a >= 12) std::swap(a, b);
    pi[a] = b - 12, sig[j] = a, re[j] = SG[r].w[j] % 12;
  }
  for (int h = 0; h < 8; h++) kap[h] = cornAt(Q, h);
  REQ(!permParity(pi, 12), "stage 3: odd pairing");
  s.pi = vld1q_u8(pi);
  s.x = cen70[neg[0]], s.y = cen70[neg[1]];
  REQ(cenF[neg[2]] >= 0, "stage 3: not one of the 12 patterns");
  s.f = cenF[neg[2]], s.b = permParity(kap, 8) ^ permParity(sig, 12) ^ SG[r].kodd ^ permParity(re, 12);
  Solver3 S;
  for (int D = Solver3::h(s); D <= maxLen; D++) { S.path.clear(); if (S.go(s, D, -1, -1)) { if (nodes) *nodes = S.nodes; return S.path; } }
  fail("stage 3: no word of at most %d moves", maxLen);
}
