// solvetest.cpp -- tests of pos.h, stage3.h and cube3.h on random positions made by random moves and from the definition.
//   solvetest CACHE N          N random starts of merged stage 3 are solved completely
//   solvetest CACHE N SEED     only merged stage 3; the exact distances are compared with the layer sizes of ../ms3_review (chi-square)
#include "stage3.h"
#include "cube3.h"
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  memoryCap(3.0);
  REQ(ac == 3 || ac == 4, "solvetest CACHE N [SEED]");
  const bool only3 = ac == 4;
  const u64 seed = only3 ? strtoull(av[3], 0, 10) : 1000;
  buildPos();
  std::mt19937_64 r(11);
  Pos I;
  for (int i = 0; i < 96; i++) I.s[i] = i;
  // the invariants of real positions hold along random words, and build() gives back a position from its pieces
  for (int n = 0; n < 200; n++) {
    Pos P = I;
    for (int k = 0; k < 40; k++) turn(P, r() % 36);
    u8 w[24], k[8], x[24];
    int t[8];
    for (int h = 0; h < 24; h++) w[h] = wingAt(P, h), x[h] = spotOfStk[P.s[stkOfSpot[h]]];
    for (int h = 0; h < 8; h++) k[h] = cornAt(P, h), t[h] = axisIndex(k[h], STK[P.s[cornStk[h][0]]].d / 2);
    const Pos Q = build(w, k, t, x);
    REQ(!memcmp(P.s, Q.s, 96), "a position made by moves is not given back from its pieces");
    REQ(permParity(k, 8) == [&] { u8 y[24]; memcpy(y, x, 24); return permParity(y, 24); }(), "parity of corners and centres");
  }
  printf("positions: 200 random words of 40 moves are rebuilt from places and twists\n");
  c3::buildCube3();
  buildStage3(av[1]);
  printf("tables %.0f s\n", secs());
  const int N = atoi(av[2]);
  std::mutex mu;
  std::map<size_t, int> h3, h4;
  double t3 = 0, t4 = 0;
  parallel(N, 1, [&](size_t i, int) {
    std::seed_seq sq{seed, (u64)i, (u64)77};
    std::mt19937_64 q(sq);
    // a random start of merged stage 3: random moves of H2 first, then random pairing inside the frame comes from build()
    u8 w[24], k[8], x[24], pl[12], ph[12];
    int t[8];
    while (true) {
      for (int j = 0; j < 12; j++) pl[j] = j, ph[j] = 12 + j;
      std::shuffle(pl, pl + 12, q), std::shuffle(ph, ph + 12, q);
      int ex = 0;
      for (int j = 0; j < 12; j++) { const int e = q() & 1; ex ^= e; w[j] = e ? ph[j] : pl[j], w[j + 12] = e ? pl[j] : ph[j]; }
      if (!ex && !permParity(w, 24)) break;
    }
    randomCorners(q, k, t);
    // centres: x and y colours anywhere on their axes, one of the 12 patterns on z
    u8 a[8];
    for (int ax = 0; ax < 2; ax++) { for (int j = 0; j < 8; j++) a[j] = 8 * ax + j; std::shuffle(a, a + 8, q); for (int j = 0; j < 8; j++) x[8 * ax + j] = a[j]; }
    const u32 f = P12z[q() % 12];
    int n0 = 16, n1 = 20;
    for (int s = 16; s < 24; s++) if (f >> s & 1) x[n0++] = s; else x[n1++] = s;
    Pos P = build(w, k, t, x);
    const double A = secs();
    const vector<int> v = solveStage3(P, 15);
    if (only3) { std::lock_guard<std::mutex> g(mu); h3[v.size()]++, t3 += secs() - A; return; }
    for (int u : v) turn(P, u);
    int fr = -1;
    for (int g = 0; g < 48; g++) if (SG[g].det == 1) { bool ok = true; for (int d = 0; d < 6; d++) { const int e = linD(SG[g].L, d); ok &= colourMask(P, d) == 15u << (4 * e); } if (ok) fr = g; }
    REQ(fr >= 0, "after stage 3 the centres are not a solved scheme");
    const double B = secs();
    const Pos P0 = rotated(P, symInv[fr]);
    const vector<int> z = c3::solve(P0, 20);
    for (int u : z) REQ(isOuter(MV[u].lay), "an inner layer in the 3x3x3 part"), turn(P, CONJ[fr][u]);
    REQ(isSolved(P), "not solved");
    std::lock_guard<std::mutex> g(mu);
    h3[v.size()]++, h4[z.size()]++, t3 += B - A, t4 += secs() - B;
  });
  if (only3) {
    const double all = 28165294080000.0, L[16] = {4, 12, 160, 1676, 18660, 211448, 2382216, 27315600, 314794288, 3560966264, 38598242136, 388883168976, 3186856984936, 14331348956376, 10179455370632, 36245666616};
    double low = 0, ob = 0, chi = 0;
    for (int d = 0; d <= 10; d++) low += L[d] / all * N, ob += h3.count(d) ? h3[d] : 0;
    printf("%d random starts, exact distances (expected from the layers of merged stage 3):  <= 10: %.0f (%.1f)", N, ob, low);
    chi = (ob - low) * (ob - low) / low;
    for (int d = 11; d <= 15; d++) { const double e = L[d] / all * N, o = h3.count(d) ? h3[d] : 0; chi += (o - e) * (o - e) / e; printf("  %d: %.0f (%.1f)", d, o, e); }
    printf("   chi-square %.2f with 5 degrees of freedom   %.2f thread-s each, %.0f s\n", chi, t3 / N, secs());
    return 0;
  }
  printf("%d random starts of merged stage 3 solved.  stage 3 lengths:", N);
  for (auto& e : h3) printf(" %zu: %d", e.first, e.second);
  printf(" (%.2f thread-s each);  3x3x3 lengths:", t3 / N);
  for (auto& e : h4) printf(" %zu: %d", e.first, e.second);
  printf(" (%.2f thread-s each)\n%.0f s, peak %.2f GB\n", t4 / N, secs(), gPeak / 1e9);
}
