// pos.h -- full positions of the 4x4x4 as sticker permutations, for the replays.
#pragma once
#include "fam.h"
struct Pos { u8 s[96]; };                     // s[i] = the place of the sticker whose home is i
static u8 wingStk[24][2], cornStk[8][3];      // stickers of the wing with home place h; of the corner with home place h, by axis
static void buildPos() {
  buildGeo();
  int nw[24] = {0}, nc = 0;
  for (int i = 0; i < 96; i++) {
    const int p = placeOfCubie[cub(STK[i].c)], k = cornerOfCubie[cub(STK[i].c)];
    if (p >= 0) wingStk[p][nw[p]++] = i;
    if (k >= 0) cornStk[k][STK[i].d / 2] = i, nc++;
  }
  for (int n : nw) REQ(n == 2, "wing stickers");
  REQ(nc == 24, "corner stickers");
}
static void turn(Pos& P, int u) { for (u8& x : P.s) x = MV[u].st[x]; }
static Pos rotated(const Pos& P, int g) { Pos r; for (int i = 0; i < 96; i++) r.s[i] = SG[g].st[P.s[i]]; return r; }                 // the whole cube is turned by g
static Pos conjugated(const Pos& P, int g) { Pos r; for (int i = 0; i < 96; i++) r.s[SG[g].st[i]] = SG[g].st[P.s[i]]; return r; }
static Pos inverted(const Pos& P) { Pos r; for (int i = 0; i < 96; i++) r.s[P.s[i]] = i; return r; }
static int wingAt(const Pos& P, int h) { return placeOfCubie[cub(STK[P.s[wingStk[h][0]]].c)]; }     // place of the wing with home h
static int cornAt(const Pos& P, int h) { return cornerOfCubie[cub(STK[P.s[cornStk[h][0]]].c)]; }
static u32 colourMask(const Pos& P, int d) { u32 m = 0; for (int i = 0; i < 4; i++) m |= 1u << spotOfStk[P.s[stkOfSpot[4 * d + i]]]; return m; }  // spots with colour d
static int wingParity(const Pos& P) { u8 w[24]; for (int h = 0; h < 24; h++) w[h] = wingAt(P, h); return permParity(w, 24); }
static Conf confOf(const Pos& P, int k) { const int j = (k + 1) % 3; const u32 a1 = colourMask(P, 2 * k); return {a1 | colourMask(P, 2 * k + 1), a1, colourMask(P, 2 * j) | colourMask(P, 2 * j + 1), wingParity(P)}; }
static bool isSolved(const Pos& P) { for (int d = 0; d < 6; d++) { int f = -1; for (int i = 0; i < 96; i++) if (STK[i].d == d) { const int e = STK[P.s[i]].d; if (f < 0) f = e; if (f != e) return false; } } return true; }
// legal: S holds one wing of every edge, and an even number of edges have the wing with home >= 12 in S
struct Legal { u32 lo[12], hi[12]; explicit Legal(const Pos& P) { for (int j = 0; j < 12; j++) lo[j] = 1u << wingAt(P, j), hi[j] = 1u << wingAt(P, j + 12); } bool operator()(u32 S) const { int x = 0; for (int j = 0; j < 12; j++) { const bool a = S & lo[j], b = S & hi[j]; if (a == b) return false; x ^= b; } return !x; } };
// a position with given wing places w[h] (any permutation), corner places k[h] with twists t[h] (sum 0 mod 3), centre spots x[i]
static int axisIndex(int place, int ax) { const Vec& c = cornerCubie[place]; int s = 1; for (int i = 0; i < 3; i++) if (!c.v[i]) s = -s; return s > 0 ? ax : (3 - ax) % 3; }  // position of an axis in clockwise order at a corner, from x
static Pos build(const u8* w, const u8* k, const int* t, const u8* x) {
  Pos P;
  memset(P.s, 255, 96);
  for (int i = 0; i < 24; i++) P.s[stkOfSpot[i]] = stkOfSpot[x[i]];
  int sum = 0;
  for (int h = 0; h < 8; h++) sum += t[h];
  REQ(sum % 3 == 0, "twists");
  for (int h = 0; h < 24; h++) { int n = 0; for (int g = 0; g < 48; g++) if (SG[g].det == 1 && SG[g].w[h] == w[h]) { n++; for (int j = 0; j < 2; j++) P.s[wingStk[h][j]] = SG[g].st[wingStk[h][j]]; } REQ(n == 1, "one rotation takes a wing to a place"); }
  for (int h = 0; h < 8; h++) { int n = 0; for (int g = 0; g < 48; g++) if (SG[g].det == 1 && SG[g].k[h] == k[h] && axisIndex(k[h], STK[SG[g].st[cornStk[h][0]]].d / 2) == t[h]) { n++; for (int j = 0; j < 3; j++) P.s[cornStk[h][j]] = SG[g].st[cornStk[h][j]]; } REQ(n == 1, "one rotation gives a corner its twist"); }
  u8 seen[96] = {0};
  for (u8 v : P.s) { REQ(v < 96 && !seen[v], "not a permutation of the stickers"); seen[v] = 1; }
  return P;
}
static void randomCorners(std::mt19937_64& r, u8* k, int* t) { for (int i = 0; i < 8; i++) k[i] = i; std::shuffle(k, k + 8, r); int s = 0; for (int i = 0; i < 7; i++) s += t[i] = r() % 3; t[7] = (30 - s) % 3; }
