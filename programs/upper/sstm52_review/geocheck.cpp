// geocheck.cpp -- compares cube.h with ../up4.h and prints the translation between the two numberings (used only to read the author's lists).
// A numbering that matches all 36 single-layer turns is unique, because the turns generate a group whose centraliser is trivial; the
// program finds every match and requires exactly one, separately for centre spots and wing places.
//   ./geocheck OUT      OUT gets three lines: my centre spot of up4 spot i; my wing place of up4 place i; my symmetry number of SYM[g]
#include "cube.h"
#include "../up4.h"
template <class A, class B> static vector<vector<int>> matches(A mine, B theirs) {  // mine(u,i), theirs(u,i): images under unit move u
  vector<vector<int>> out;
  for (int z = 0; z < 24; z++) {
    vector<int> f(24, -1), q{0};
    f[0] = z;
    bool ok = true;
    for (size_t k = 0; k < q.size() && ok; k++) for (int u = 0; u < 36 && ok; u++) {
      int i = q[k], j = theirs(u, i), v = mine(u, f[i]);
      if (f[j] < 0) f[j] = v, q.push_back(j);
      else ok = f[j] == v;
    }
    if (ok && q.size() == 24) out.push_back(f);
  }
  return out;
}
int main(int ac, char** av) {
  guardMemory(0.5);
  buildCube();
  int id[36], n = 0;
  for (int m = 0; m < NBM; m++) if (BMV[m].i == BMV[m].j) id[unitIndex(BMV[m].ax, BMV[m].i, BMV[m].t)] = m, n++;
  NEED(n == 36 && NBM == 63, "36 single-layer moves in up4.h");
  auto C = matches([](int u, int i) { return (int)TU[u].c[i]; }, [&](int u, int i) { return (int)BMV[id[u]].x[i]; });
  auto W = matches([](int u, int i) { return (int)TU[u].w[i]; }, [&](int u, int i) { return (int)BMV[id[u]].w[i]; });
  printf("numberings that match all 36 single-layer turns: centre spots %zu, wing places %zu\n", C.size(), W.size());
  NEED(C.size() == 1 && W.size() == 1, "the match is not unique");
  auto &c = C[0], &w = W[0];
  auto mapSet = [](const vector<int>& f, u32 s) { u32 r = 0; for (int i = 0; i < 24; i++) if (s >> i & 1) r |= 1u << f[i]; return r; };
  // the 27 wide blocks of up4.h are products of the turns of their two layers, on centres, wings and corner stickers, and cost 2
  int wide = 0;
  for (int m = 0; m < NBM; m++) {
    const BM& b = BMV[m];
    if (b.i == b.j) continue;
    NEED(b.j == b.i + 1, "block width");
    const BM &p = BMV[id[unitIndex(b.ax, b.i, b.t)]], &q = BMV[id[unitIndex(b.ax, b.j, b.t)]];
    for (int i = 0; i < 24; i++) NEED(q.x[p.x[i]] == b.x[i] && q.w[p.w[i]] == b.w[i] && q.c[p.c[i]] == b.c[i], "block %d is not the product of its layers", m);
    wide++;
  }
  printf("%d wide blocks of up4.h = product of their two single layers (SSTM cost 2 = two unit moves)\n", wide);
  int sym[48];
  for (int g = 0; g < 48; g++) {
    sym[g] = -1;
    for (int h = 0; h < 48; h++) {
      bool ok = RG[h].det == SYM[g].det;
      for (int i = 0; i < 24 && ok; i++) ok = RG[h].c[c[i]] == c[SYM[g].x[i]] && RG[h].w[w[i]] == w[SYM[g].w[i]];
      if (ok) NEED(sym[g] < 0, "two matches"), sym[g] = h;
    }
    NEED(sym[g] >= 0, "symmetry %d of up4.h not found", g);
  }
  u32 low = 0, hi = 0, f[6] = {};
  for (int i = 0; i < 24; i++) (WCLASS[i] == 0 ? low : hi) |= 1u << i, f[FACE[i]] |= 1u << i;
  u32 L = mapSet(w, low);
  printf("up4.h's class 0 of wings is my %s\n", L == LOWS ? "LOW" : L == (ALL24 ^ LOWS) ? "HIGH" : "neither");
  NEED(L == LOWS || L == (ALL24 ^ LOWS), "LOW");
  for (int i = 0; i < 24; i++) NEED(w[PARTNER[i]] == MATE[w[i]], "mates");
  for (int k = 0; k < 6; k++) NEED(mapSet(c, f[k]) == FACES[k], "face %d", k);  // up4: 0 L 1 R 2 D 3 U 4 B 5 F = x-, x+, y-, y+, z-, z+
  printf("48 symmetries, mates and faces agree\n");
  // facts used by the review: unit moves that keep the z spots; stage 3 unit moves; closure under symmetries
  int k2 = 0, k3 = 0;
  for (int u = 0; u < 36; u++) k2 += UC[u](AXS[2]) == AXS[2], k3 += stage3Move(TU[u]);
  int all43 = 0, made = 0;
  for (int m = 0; m < NBM; m++) {
    u32 z = f[4] | f[5], r = 0;
    for (int i = 0; i < 24; i++) if (z >> i & 1) r |= 1u << BMV[m].x[i];
    if (r != z) continue;
    all43++;
    const BM& b = BMV[m];
    bool parts = true;
    for (int l = b.i; l <= b.j; l++) parts &= UC[unitIndex(b.ax, l, b.t)](AXS[2]) == AXS[2];
    made += parts;
  }
  printf("blocks that keep the F/B spots: %d; all of them are products of single layers that keep them: %s; such single layers: %d; stage 3 single layers: %d\n", all43, made == all43 ? "yes" : "NO", k2, k3);
  NEED(all43 == 43 && made == 43 && k2 == 28 && k3 == 20, "move counts");
  for (int g = 0; g < 48; g++) for (int u = 0; u < 36; u++) {
    int found = 0;
    for (int v = 0; v < 36; v++) {
      bool ok = TU[v].wodd == TU[u].wodd;
      for (int i = 0; i < 24 && ok; i++) ok = RG[g].c[TU[u].c[i]] == TU[v].c[RG[g].c[i]] && RG[g].w[TU[u].w[i]] == TU[v].w[RG[g].w[i]];
      found += ok;
    }
    NEED(found == 1, "symmetry %d does not map unit move %d to one unit move", g, u);
  }
  printf("every symmetry maps the 36 unit moves one to one onto themselves\n");
  if (ac > 1) {
    FILE* o = fopen(av[1], "w");
    NEED(o, "cannot write %s", av[1]);
    for (int i = 0; i < 24; i++) fprintf(o, "%d ", c[i]);
    fprintf(o, "\n");
    for (int i = 0; i < 24; i++) fprintf(o, "%d ", w[i]);
    fprintf(o, "\n");
    for (int g = 0; g < 48; g++) fprintf(o, "%d ", sym[g]);
    fprintf(o, "\n");
    fclose(o);
  }
  printf("GEOMETRY AGREES  (%.1f s)\n", now());
}
