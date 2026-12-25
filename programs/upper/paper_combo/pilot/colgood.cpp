// colgood.cpp -- the stage-2 start columns that are GOOD at depth D: proved covered by the exact labelling test (coverz_desc's class
// lines), or with an F/B pattern in P12 (Computation 6.5 of the paper: all 5,856 P12 column classes are covered at depth 9 in BTM).
// Expands each column class to its columns with coverz.cpp's own class action (included unchanged, main renamed) and writes a
// frame-free bit table over the up4.h centre spots:
//     bit  (v16 << 8 | v8) << 1 | p      v16 = pext(UD-coloured spots, 16 U/D/R/L spots)  (either pair: both complements are set)
//                                        v8  = pext(colour-B spots, 8 F/B spots)            (either colour: both complements are set)
// set iff the column is good.  Classes missing from the class file, bad or undecided are NOT good.
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/pilot_bin/colgood" colgood.cpp
//   S2_ALLFB=1 "$TMPDIR/pilot_bin/colgood" <metric 0..2> <design> <classes.txt> <out.bits> [p12good=1]
// p12good=1 counts every P12 column as good (true for BTM ext47 at depth 9); pass 0 at any other depth or metric.
// All runs for the paper use 0.
#define main coverz_main
#include "../../merge12/coverz.cpp"
#undef main

int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  CHECK(ac == 5 || ac == 6, "usage: colgood METRIC DESIGN classes.txt out.bits [p12good=1]");
  const bool p12good = ac == 6 ? atoi(av[5]) != 0 : true;
  CHECK(ALLFB, "set S2_ALLFB=1");
  int met = atoi(av[1]), des = -1;
  for (int i = 0; i < 4; i++)
    if (!strcmp(av[2], DESN[i])) des = i;
  CHECK(met >= 0 && met < 3 && des >= 0, "metric, design");
  Model M(met, (Design)des);
  Cols C(M);
  CHECK(FBs == 0xff0000u && SPOTS == 0x00ffffu, "centre spots of up4.h (FBs %06x)", FBs);
  const int nf = C.nf;
  CHECK(nf == 35, "all 35 FB classes");
  for (int i = 0; i < nf; i++) CHECK(C.fl[i] == i, "start FB list");
  // status of each class: 1 covered, 0 bad, 2 undecided, 3 missing
  vector<int> st(C.cl.size(), 3);
  map<string, int> cnt;
  {
    FILE* f = fopen(av[3], "r");
    CHECK(f, "cannot open %s", av[3]);
    char line[512];
    while (fgets(line, sizeof line, f)) {
      int k, c, i, p, sz;
      double sh;
      char s[32];
      if (sscanf(line, "CLASS %d %d %d %d %d %lf %31s", &k, &c, &i, &p, &sz, &sh, s) != 7) continue;
      CHECK(k >= 0 && k < (int)C.cl.size(), "class %d", k);
      auto& K = C.cl[k];
      CHECK(K.c == c && K.i == i && K.p == p && K.size == sz, "class %d does not match: %d %d %d %d", k, c, i, p, sz);
      int v = !strcmp(s, "covered") ? 1 : !strcmp(s, "bad") ? 0 : !strcmp(s, "undecided") ? 2 : -1;
      CHECK(v >= 0, "status %s", s);
      CHECK(st[k] == 3, "class %d twice", k);
      st[k] = v;
      cnt[s]++;
    }
    fclose(f);
  }
  vector<bool> isP12(nf, false);
  for (int f : M.f12) isP12[f] = true;
  // expand to columns
  vector<int8_t> col((size_t)M.NC * nf * 2, -1);
  u64 p12bad = 0, p12missing = 0;
  for (size_t k = 0; k < C.cl.size(); k++) {
    auto& K = C.cl[k];
    int v = st[k];
    if (isP12[K.i]) {
      if (v == 0 || v == 2) p12bad++;
      if (v == 3) p12missing++;
    }
    int good = v == 1 || (p12good && isP12[K.i]);
    for (int a = 0; a < 32; a++) {
      size_t q = (size_t)C.act[a][K.c * nf + K.i] * 2 + K.p;
      CHECK(col[q] == -1 || col[q] == good, "column %zu in two classes", q);
      col[q] = good;
    }
  }
  for (auto v : col) CHECK(v >= 0, "a column in no class");
  if (p12good) CHECK(p12bad == 0, "%llu P12 classes are bad or undecided: contradicts Computation 6.5", (unsigned long long)p12bad);
  // frame-free bits
  vector<u64> bits((1u << 25) / 64, 0), seen((1u << 25) / 64, 0);
  u64 nGood = 0, nAll = 0;
  vector<u64> byF(nf, 0), byFp[2] = {vector<u64>(nf, 0), vector<u64>(nf, 0)};
  for (int c = 0; c < M.NC; c++)
    for (int f = 0; f < nf; f++)
      for (int p = 0; p < 2; p++) {
        bool g = col[((size_t)c * nf + f) * 2 + p];
        u32 ud = M.cu[c], fb = M.fu[f];
        CHECK(!(ud & ~SPOTS) && __builtin_popcount(ud) == 8 && !(fb & ~FBs) && __builtin_popcount(fb) == 4, "masks");
        for (u32 u : {ud, SPOTS ^ ud})
          for (u32 v : {fb, FBs ^ fb}) {
            u32 idx = (pextS(u, SPOTS) << 8 | pextS(v, FBs)) << 1 | p;
            CHECK(!(seen[idx >> 6] >> (idx & 63) & 1), "entry %u twice", idx);
            seen[idx >> 6] |= 1ull << (idx & 63);
            nAll++;
            if (g) bits[idx >> 6] |= 1ull << (idx & 63), nGood++;
          }
        if (g) byF[f]++, byFp[p][f]++;
      }
  CHECK(nAll == 12870ull * 70 * 2, "entries %llu", (unsigned long long)nAll);
  printf("colgood %s %s: %zu column classes in the model; in %s:", METN[met], DESN[des], C.cl.size(), av[3]);
  for (auto& x : cnt) printf(" %s %d", x.first.c_str(), x.second);
  printf("; missing %zu\n", (size_t)count(st.begin(), st.end(), 3));
  if (p12good) printf("P12 classes: none bad or undecided; %llu not in the file (good by Computation 6.5)\n", (unsigned long long)p12missing);
  else printf("P12 classes NOT assumed good: %llu bad or undecided, %llu not in the file\n", (unsigned long long)p12bad, (unsigned long long)p12missing);
  printf("good entries (8-of-16 x 4-of-8 x parity): %llu of %llu (%.4f%%)\n", (unsigned long long)nGood, (unsigned long long)nAll,
         100.0 * nGood / nAll);
  printf("good columns per F/B class (of %d centre classes x 2 parities; p=0 / p=1):\n", M.NC);
  for (int f = 0; f < nf; f++)
    printf("  FB %2d  %06x%s  %6llu  (%llu / %llu)\n", f, M.fu[f], isP12[f] ? " P12" : "    ", (unsigned long long)byF[f],
           (unsigned long long)byFp[0][f], (unsigned long long)byFp[1][f]);
  FILE* fo = fopen(av[4], "wb");
  CHECK(fo && fwrite(bits.data(), 8, bits.size(), fo) == bits.size(), "write %s", av[4]);
  fclose(fo);
  printf("wrote %s (%zu bytes)\n", av[4], bits.size() * 8);
}
