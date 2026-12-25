// geotest.cpp -- checks of geo.h, the translation of the authors' numbering, and the hand-off to merged stage 3.
//   geotest MAPFILE      writes: my spot of up4 spot i (24 numbers), my wing place of up4 place i (24), my symmetry of SYM[g] (48)
// Part 1: up4.h (used only to read the authors' lists).  A numbering that matches all 36 single layer turns is unique; the program finds all of them.
// Part 2: labellings.  Legal sets are counted from the definition; moves and symmetries are tested on random pairings.
// Part 3: ../ms3_review/model.h (the program that recomputed merged stage 3).  Every position that stages 1+2 can end in is one of its states:
//         its low/high places, its 12 F/B patterns, its 20 unit moves and its evenness condition are compared with the ones used here.
#include "geo.h"
#include "../up4.h"
#undef CHECK
#include "../ms3_review/model.h"
#undef CHECK

template <class A, class B> static vector<vector<int>> numberings(A mine, B theirs) {
  vector<vector<int>> all;
  for (int start = 0; start < 24; start++) {
    vector<int> f(24, -1), q{0};
    f[0] = start;
    bool ok = true;
    for (size_t k = 0; k < q.size(); k++) for (int u = 0; u < 36; u++) {
      const int j = theirs(u, q[k]), v = mine(u, f[q[k]]);
      if (f[j] < 0) f[j] = v, q.push_back(j); else if (f[j] != v) ok = false;
    }
    if (ok && q.size() == 24) all.push_back(f);
  }
  return all;
}
int main(int ac, char** av) {
  memoryCap(1.0);
  REQ(ac == 2, "usage: geotest MAPFILE");
  buildGeo();
  // ---------------------------------------------------------------- 1. up4.h
  int id[36];
  for (int& x : id) x = -1;
  REQ(NBM == 63, "63 block moves");
  for (int m = 0; m < 63; m++) if (BMV[m].i == BMV[m].j) id[12 * BMV[m].ax + 3 * BMV[m].i + BMV[m].t - 1] = m;
  for (int u = 0; u < 36; u++) REQ(id[u] >= 0, "single layer move missing in up4.h");
  auto cs = numberings([](int u, int i) { return (int)MV[u].x[i]; }, [&](int u, int i) { return (int)BMV[id[u]].x[i]; });
  auto ws = numberings([](int u, int i) { return (int)MV[u].w[i]; }, [&](int u, int i) { return (int)BMV[id[u]].w[i]; });
  printf("up4.h: numberings that match all 36 single layer turns: spots %zu, wing places %zu\n", cs.size(), ws.size());
  REQ(cs.size() == 1 && ws.size() == 1, "not unique");
  const vector<int>&c = cs[0], &w = ws[0];
  for (int m = 0; m < 63; m++) {  // the authors number a move m = 21*axis + 3*block + t-1 with blocks 00 01 11 12 22 23 33
    static const int BL[7][2] = {{0, 0}, {0, 1}, {1, 1}, {1, 2}, {2, 2}, {2, 3}, {3, 3}};
    const BM& b = BMV[m];
    REQ(b.ax == m / 21 && b.i == BL[m / 3 % 7][0] && b.j == BL[m / 3 % 7][1] && b.t == m % 3 + 1, "move numbering of up4.h");
    u8 x[24], y[24];
    for (int i = 0; i < 24; i++) x[i] = y[i] = i;
    for (int l = b.i; l <= b.j; l++) for (int i = 0; i < 24; i++) x[i] = MV[12 * b.ax + 3 * l + b.t - 1].x[x[i]], y[i] = MV[12 * b.ax + 3 * l + b.t - 1].w[y[i]];
    for (int i = 0; i < 24; i++) REQ(x[c[i]] == c[b.x[i]] && y[w[i]] == w[b.w[i]], "block %d is not the product of its layers", m);
  }
  printf("up4.h: all 63 blocks are products of single layers (cost in SSTM = number of layers); move m = 21*axis + 3*block + t-1\n");
  int sym[48];
  for (int g = 0; g < 48; g++) {
    sym[g] = -1;
    for (int h = 0; h < 48; h++) { bool ok = SG[h].det == SYM[g].det; for (int i = 0; i < 24 && ok; i++) ok = SG[h].x[c[i]] == c[SYM[g].x[i]] && SG[h].w[w[i]] == w[SYM[g].w[i]]; if (ok) REQ(sym[g] < 0, "two matches"), sym[g] = h; }
    REQ(sym[g] >= 0, "symmetry %d", g);
  }
  u32 l0 = 0;
  for (int i = 0; i < 24; i++) { if (WCLASS[i] == 0) l0 |= 1u << w[i]; REQ(w[PARTNER[i]] == (w[i] + 12) % 24, "mates"); REQ(c[i] / 4 == FACE[i], "faces"); }
  printf("up4.h: symmetries, mates and faces agree; its wing class 0 is my %s\n", l0 == LOW ? "LOW" : l0 == HIGH ? "HIGH" : "neither");
  REQ(l0 == LOW || l0 == HIGH, "wing classes");
  int keep = 0, h2 = 0, evenSym = 0;
  for (int u = 0; u < 36; u++) keep += MX[u](axisMask(2)) == axisMask(2), h2 += h2Unit(MV[u]);
  for (int g = 0; g < 48; g++) evenSym += !SG[g].wodd;
  printf("unit moves: 36; %d keep the z spots (stage 2), %d are merged stage 3 moves; symmetries that are even on the wing places: %d of 48\n", keep, h2, evenSym);
  REQ(keep == 28 && h2 == 20 && evenSym == 48, "counts");
  FILE* f = fopen(av[1], "w");
  REQ(f, "cannot write %s", av[1]);
  for (int i = 0; i < 24; i++) fprintf(f, "%d ", c[i]);
  fprintf(f, "\n");
  for (int i = 0; i < 24; i++) fprintf(f, "%d ", w[i]);
  fprintf(f, "\n");
  for (int g = 0; g < 48; g++) fprintf(f, "%d ", sym[g]);
  fprintf(f, "\n");
  fclose(f);
  // ---------------------------------------------------------------- 2. labellings
  std::mt19937_64 rng(51);
  long tested = 0;
  for (int rep = 0; rep < 300; rep++) {
    // a random wing arrangement at[home place] = place; own names: pair k has its low wing at at[k]
    u8 at[24];
    for (int i = 0; i < 24; i++) at[i] = i;
    std::shuffle(at, at + 24, rng);
    const int p = permParity(at, 24);
    int legal = 0;
    for (int e = 0; e < 4096; e++) {
      u8 s[12], t[12];
      for (int k = 0; k < 12; k++) s[k] = at[e >> k & 1 ? k + 12 : k], t[k] = at[e >> k & 1 ? k : k + 12];
      const bool even = !(__builtin_popcount(e) & 1);
      REQ((sgnMS(s, t) == p) == even, "legal = an even number of exchanged names");
      legal += even;
      if (e % 64 == 5) {  // numbering of the pairs does not matter; moves and symmetries carry legal sets to legal sets
        int o[12];
        for (int k = 0; k < 12; k++) o[k] = k;
        std::shuffle(o, o + 12, rng);
        u8 s2[12], t2[12];
        for (int k = 0; k < 12; k++) s2[k] = s[o[k]], t2[k] = t[o[k]];
        REQ(sgnMS(s2, t2) == sgnMS(s, t), "numbering of the pairs");
        const int u = rng() % 36, g = rng() % 48;
        for (int k = 0; k < 12; k++) s2[k] = MV[u].w[s[k]], t2[k] = MV[u].w[t[k]];
        REQ(sgnMS(s2, t2) == (sgnMS(s, t) ^ MV[u].wodd), "a move changes the sign by its wing parity");
        for (int k = 0; k < 12; k++) s2[k] = SG[g].w[s[k]], t2[k] = SG[g].w[t[k]];
        REQ(sgnMS(s2, t2) == sgnMS(s, t), "a symmetry keeps the sign");
        tested++;
      }
    }
    REQ(legal == 2048, "legal sets");
  }
  printf("labellings: 300 random arrangements: legal sets are exactly the 2048 with an even number of exchanged names; %ld move/symmetry tests\n", tested);
  // ---------------------------------------------------------------- 3. merged stage 3 of ../ms3_review
  Model m(0);  // SSTM
  auto place = [&](const V3& p) { return placeOfCubie[cub(Vec{{(p[0] + 3) / 2, (p[1] + 3) / 2, (p[2] + 3) / 2}})]; };
  u32 lo = 0, hi = 0;
  int slotOfPlace[24];
  for (int k = 0; k < 12; k++) {
    const int a = place(m.lowPos[k]), b = place(m.highPos[k]);
    lo |= 1u << a, hi |= 1u << b;
    slotOfPlace[a] = slotOfPlace[b] = k;
    REQ((a + 12) % 24 == b, "slot %d: low and high place are not the two wings of one edge", k);
  }
  printf("ms3_review: its low places are my %s, its high places my %s\n", lo == LOW ? "LOW" : "HIGH", hi == HIGH ? "HIGH" : "LOW");
  REQ((lo == LOW && hi == HIGH) || (lo == HIGH && hi == LOW), "LOW/HIGH differ");
  int spotOf[3][8];  // its axes: 0 = y (U/D), 1 = x (R/L), 2 = z (F/B)
  static const int AX[3] = {1, 0, 2};
  for (int a = 0; a < 3; a++) for (int i = 0; i < 8; i++) {
    const V3& p = m.spots[a][i];
    const Vec v{{(p[0] + 3) / 2, (p[1] + 3) / 2, (p[2] + 3) / 2}};
    spotOf[a][i] = spotOfStk[stkId(v, 2 * AX[a] + (v.v[AX[a]] == 3))];
    REQ(spotOf[a][i] / 8 == AX[a], "spots of an axis");
  }
  auto toMask = [&](int a, int pat) { u32 r = 0; for (int i = 0; i < 8; i++) if (pat >> i & 1) r |= 1u << spotOf[a][i]; return r; };
  std::set<u32> fb;
  for (int t : m.patF) fb.insert(toMask(2, t));
  REQ(fb == std::set<u32>(P12z.begin(), P12z.end()), "the 12 F/B patterns differ");
  for (int a = 0; a < 2; a++) { std::set<u32> s; for (int t : m.pat70) s.insert(toMask(a, t)); REQ(s.size() == 70, "70 patterns"); for (u32 x : s) REQ(!(x & ~axisMask(AX[a])) && __builtin_popcount(x) == 4, "pattern"); }
  printf("ms3_review: the same 12 F/B patterns; all 70 patterns on each of the other axes; both values of its parity bit: %zu x 70 x 70 x 2 = %zu configurations\n", fb.size(), fb.size() * 9800);
  REQ(NC == 117600, "configurations");
  REQ(m.moves.size() == 20, "20 unit moves");
  int same = 0;
  for (auto& mv : m.moves) {
    int hit = 0;
    for (int u = 0; u < 36; u++) if (h2Unit(MV[u])) {
      bool ok = true;
      for (int a = 0; a < 3 && ok; a++) for (int i = 0; i < 8 && ok; i++) ok = MV[u].x[spotOf[a][i]] == spotOf[mv.sp[a * 8 + i] / 8][mv.sp[a * 8 + i] % 8];
      P12 L, H;
      for (int k = 0; k < 12; k++) L[k] = slotOfPlace[MV[u].w[place(m.lowPos[k])]], H[k] = slotOfPlace[MV[u].w[place(m.highPos[k])]];
      ok = ok && mv.t == Tr{H, invP(L), 0};
      hit += ok;
    }
    REQ(hit == 1, "move %s of ms3_review is not one of my merged stage 3 moves", mv.name.c_str());
    same++;
  }
  printf("ms3_review: its %d unit moves are my %d merged stage 3 moves\n", same, h2);
  // the matching: pi(low slot k) = high slot of the partner.  Its parity is the wing parity plus the number of pairs whose home-low wing is on HIGH.
  for (int rep = 0; rep < 20000; rep++) {
    u8 s[12], t[12], at[24];
    for (int k = 0; k < 12; k++) s[k] = k, t[k] = k + 12;
    std::shuffle(s, s + 12, rng), std::shuffle(t, t + 12, rng);
    int flips = 0;
    for (int k = 0; k < 12; k++) { const int e = rng() & 1; flips += e; at[k] = e ? t[k] : s[k], at[k + 12] = e ? s[k] : t[k]; }
    P12 pi;
    for (int k = 0; k < 12; k++) pi[slotOfPlace[s[k]]] = slotOfPlace[t[k]];
    REQ(parityOf(pi) == (permParity(at, 24) ^ (flips & 1)), "parity of the matching");
  }
  printf("hand-off: parity of ms3_review's matching = wing parity + number of flipped pairs (20,000 random cases), so 'wing parity 0 and an even number of\n"
         "          exchanged names' gives exactly its even matchings.  S = HIGH is S = LOW with all 12 names exchanged (even).\n");
  printf("GEOTEST PASSED  %.1f s, peak %.2f GB\n", secs(), footprintBytes() / 1e9);
}
