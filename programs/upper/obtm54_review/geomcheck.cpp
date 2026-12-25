// geomcheck.cpp -- (1) the reviewer's geometry equals ../up4.h up to renaming places (explicit bijections, unique given the face labels),
// (2) the facts used in the argument, checked on all centre, wing and corner stickers.  Writes the translation tables for reading the
// author's data files:  geomcheck OUTFILE
#include "geom.h"
#include "../up4.h"
static bool extend(int seed, bool centres, const std::vector<int>& mapMove, std::vector<int>& phi) {  // phi(BMV[m](i)) = MV[mapMove[m]](phi(i))
  phi.assign(24, -1);
  phi[0] = seed;
  std::vector<int> st{0};
  while (!st.empty()) {
    int i = st.back();
    st.pop_back();
    for (int m = 0; m < NBM; m++) {
      int j = centres ? BMV[m].x[i] : BMV[m].w[i];
      const Action& a = MV[mapMove[m]].a;
      int t = centres ? a.c[phi[i]] : a.w[phi[i]];
      if (phi[j] < 0) phi[j] = t, st.push_back(j);
      else if (phi[j] != t) return false;
    }
  }
  std::vector<int> s = phi;
  std::sort(s.begin(), s.end());
  for (int i = 0; i < 24; i++) if (s[i] != i) return false;
  return true;
}
int main(int ac, char** av) {
  REQUIRE(ac == 2, "usage: geomcheck OUTFILE");
  memCap(1.0);
  geomInit();
  // ---- (1) comparison with up4.h
  std::vector<int> X, W, mm;
  int dir = 0, nx = 0, nw = 0;
  for (int d : {1, -1}) {  // turn direction of up4.h relative to mine
    std::vector<int> mapMove;
    for (int m = 0; m < NBM; m++) {
      int t = d == 1 ? BMV[m].t : 4 - BMV[m].t, k = -1;
      for (size_t q = 0; q < MV.size(); q++) if (MV[q].b.ax == BMV[m].ax && MV[q].b.lo == BMV[m].i && MV[q].b.hi == BMV[m].j && MV[q].b.t == t) k = q;
      REQUIRE(k >= 0, "move %d of up4.h not found", m);
      mapMove.push_back(k);
    }
    for (int s = 0; s < 24; s++) {
      std::vector<int> phi;
      if (extend(s, true, mapMove, phi)) { bool f = true; for (int i = 0; i < 24; i++) f &= faceOf(CEN[phi[i]]) == FACE[i]; if (f) { nx++; X = phi; dir = d; mm = mapMove; } }
    }
    if (dir == d) for (int s = 0; s < 24; s++) {
      std::vector<int> phi;
      if (extend(s, false, mapMove, phi)) { bool f = true; for (int i = 0; i < 24; i++) f &= PARTN[phi[i]] == phi[PARTNER[i]]; if (f) { nw++; W = phi; } }
    }
  }
  printf("bijections up4.h -> own geometry: centres %d, wings %d (turn direction %+d)\n", nx, nw, dir);
  REQUIRE(nx == 1 && nw >= 1, "geometries differ");
  // wings: if several bijections commute with all moves they would differ by a central permutation; insist on uniqueness
  REQUIRE(nw == 1, "wing bijection not unique");
  // the wing bijection must belong to the same rigid identification as the centre one: check every symmetry of up4.h (acts on both)
  int symOK = 0;
  for (int s = 0; s < 48; s++) for (int g = 0; g < 48; g++) {
    bool ok = SYMS[g].det == SYM[s].det;
    for (int i = 0; i < 24 && ok; i++) ok = SYMS[g].a.c[X[i]] == X[SYM[s].x[i]] && SYMS[g].a.w[W[i]] == W[SYM[s].w[i]];
    symOK += ok;
  }
  REQUIRE(symOK == 48, "symmetry tables differ (%d of 48 matched)", symOK);
  u32 low = 0;
  for (int i = 0; i < 24; i++) if (WCLASS[i] == 0) low |= 1u << W[i];
  REQUIRE(low == LOWW || low == (FULL24 ^ LOWW), "WCLASS differs from my LOW/HIGH");
  // P12 and costs from the definitions in stages.cpp, evaluated on up4.h's tables
  {
    auto so = [](const BM& m) { return m.i == m.j && (m.i == 0 || m.i == 3); };
    std::vector<u32> v{0};
    for (int i = 0; i < 24; i++) if (FACE[i] == 4) v[0] |= 1u << i;
    for (size_t k = 0; k < v.size(); k++) for (int m = 0; m < NBM; m++) if (BMV[m].t == 2 || (so(BMV[m]) && BMV[m].ax != 2)) {
      u32 t = 0;
      for (int i = 0; i < 24; i++) if (v[k] >> i & 1) t |= 1u << BMV[m].x[i];
      if (std::find(v.begin(), v.end(), t) == v.end()) v.push_back(t);
    }
    std::set<u32> a;
    for (u32 p : v) { u32 t = 0; for (int i = 0; i < 24; i++) if (p >> i & 1) t |= 1u << X[i]; a.insert(t); }
    REQUIRE(a == std::set<u32>(P12[2].begin(), P12[2].end()), "P12 differs");
    for (int m = 0; m < NBM; m++) { bool outer = BMV[m].i == 0 || BMV[m].j == 3; REQUIRE((outer ? 1 : 2) == MV[mm[m]].cost, "cost of move %d", m); }
  }
  printf("same 63 moves, OBTM costs, 48 symmetries, faces, partners, LOW/HIGH, P12\n");
  // ---- (2) facts
  std::vector<Action> rot;
  for (int g : ROTS) { REQUIRE(SYMS[g].a.wodd == 0, "a rotation is odd on wings"); rot.push_back(SYMS[g].a); }
  int n1 = 0, n2 = 0, qodd = 0;
  for (auto& m : MV) {
    bool unit = m.cost == 1 && m.b.hi - m.b.lo <= 1;
    if (unit) continue;
    bool ok = false;
    if (m.cost == 1) { for (int u : UNIT) for (auto& r : rot) ok |= sameAction(compose(MV[u].a, r), m.a); n1++; }
    else {
      for (int u : UNIT) for (auto& r : rot) REQUIRE(!sameAction(compose(MV[u].a, r), m.a), "an inner block turn is a single unit move");
      for (int u : UNIT) for (int v : UNIT) if (!ok) for (auto& r : rot) ok |= sameAction(compose(compose(MV[u].a, MV[v].a), r), m.a);
      n2++;
    }
    REQUIRE(ok, "move (%d,%d,%d,%d) is not a product of unit moves and a rotation", m.b.ax, m.b.lo, m.b.hi, m.b.t);
  }
  for (auto& m : MV) if (m.b.lo == m.b.hi && m.b.t == 1) qodd += m.a.wodd == (m.cost == 2);
  printf("%d three-layer turns = unit move then rotation; %d inner turns = two unit moves then rotation (never one); rotations even on wings; "
         "outer layer quarter turns even, inner ones odd: %d of 12\n", n1, n2, qodd);
  REQUIRE(n1 == 18 && n2 == 27 && qodd == 12, "counts");
  // unit moves are closed under conjugation by all 48 symmetries, and inverses are unit moves
  for (int g = 0; g < 48; g++) for (int u : UNIT) {
    int hit = 0;
    for (int v : UNIT) hit += sameAction(compose(MV[u].a, SYMS[g].a), compose(SYMS[g].a, MV[v].a));  // g u g^-1 = v  (as "first u then g" = "first g then v")
    REQUIRE(hit == 1, "conjugation");
  }
  // P12 per axis is closed under complement in the axis and permuted by all 48 symmetries; LOW is kept or swapped by the symmetries of the z axis
  for (int a = 0; a < 3; a++) for (u32 p : P12[a]) {
    REQUIRE(inP12(a, AX[a] ^ p), "P12 not closed under complement");
    for (int g = 0; g < 48; g++) { int b = axisOfSet(SXI[g](AX[a])); REQUIRE(b >= 0 && inP12(b, SXI[g](p)), "P12 not closed under symmetry"); }
  }
  int keepz = 0;
  for (int g = 0; g < 48; g++) if (SXI[g](AX[2]) == AX[2]) { u32 t = SWI[g](LOWW); REQUIRE(t == LOWW || t == (FULL24 ^ LOWW), "LOW"); keepz++; }
  REQUIRE(keepz == 16, "z axis symmetries");
  printf("unit moves closed under the 48 symmetries; P12 closed under colour exchange and symmetries; LOW/HIGH kept or exchanged by the 16 z-axis symmetries\n");
  FILE* f = fopen(av[1], "w");
  REQUIRE(f, "cannot write %s", av[1]);
  fprintf(f, "X"); for (int i = 0; i < 24; i++) fprintf(f, " %d", X[i]);
  fprintf(f, "\nW"); for (int i = 0; i < 24; i++) fprintf(f, " %d", W[i]);
  fprintf(f, "\nM"); for (int m = 0; m < NBM; m++) fprintf(f, " %d", mm[m]);
  fprintf(f, "\n");
  fclose(f);
  printf("GEOMCHECK PASSED; wrote %s\n", av[1]);
}
