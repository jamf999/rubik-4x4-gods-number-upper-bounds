// famtable.cpp -- which (column class, depth) pairs satisfy the family lemma "B_k = empty" (see ../families.cpp), per metric, by complete
// searches.  ../families.cpp is included with its main renamed: it computes F_{K-1} (bmLo) and F_K (bmHi)
// exactly for all 48 columns (12 patterns x b-axis x par) and provides the complete bad-matching search.
// families.cpp itself prints the status of at most 3 failing columns; this driver prints every column, grouped:
//   ORBIT  = geometric column class: the orbit of the column under the 64 maps that keep the F/B axis (16 cube symmetries x renaming
//            pair A's colours x exchanging pairs B and C).  Status is a property of the orbit (checked: every distinct bitmap is searched).
//   GROUP  = columns with identical bitmaps (searched once).
//
//   clang++ -O3 -std=c++17 -mcpu=native -w -o "$TMPDIR/famtable" famtable.cpp
//   M12_MEMCAP=1500000000 M12_THREADS=3 nice -n 10 "$TMPDIR/famtable" <metric 0 SSTM | 2 BTM | 1 OBTM> <K> <hashbits> <seconds per column>
#define main families_main
#include "../families.cpp"
#undef main

int main(int ac, char** av) {
  CHECK(ac >= 5, "usage: famtable metric K hashbits seconds");
  double SEC = atof(av[4]);
  setvbuf(stdout, 0, _IOLBF, 0);
  {
    const char* fa[] = {"families", av[1], av[2], av[3]};
    CHECK(families_main(4, (char**)fa) == 0, "families");
  }
  if (const char* e = getenv("M12_THREADS")) NT = atoi(e);
  int K = atoi(av[2]);
  // column names and geometric orbits
  auto colName = [&](int c) {
    char b[64];
    snprintf(b, 64, "%06x/%s/p%d", P12[c / 4], (c / 2) & 1 ? "RL" : "UD", c & 1);
    return string(b);
  };
  vector<int> orbit(48, -1);
  for (int c = 0; c < 48; c++) {
    if (orbit[c] >= 0) continue;
    St s{FBs, P12[c / 4], (c / 2) & 1 ? RLs : UDs, LOW, (u8)(c & 1)};
    for (auto& y : stabFB) {
      St u = applySym(y, s);
      int d = colOf(u.a1, u.b, u.par);
      CHECK(orbit[d] < 0 || orbit[d] == c, "orbits");
      orbit[d] = c;
    }
  }
  vector<u32> B = ballots();
  printf("\nfamtable %s K=%d: column orbits under the 64 maps keeping F/B:\n", metricName(MET), K);
  for (int c = 0; c < 48; c++)
    if (orbit[c] == c) {
      printf("  orbit %2d:", c);
      for (int d = 0; d < 48; d++)
        if (orbit[d] == c) printf(" %s", colName(d).c_str());
      printf("\n");
    }
  for (int pass = 0; pass < 2; pass++) {
    const vector<u64>& bm = pass ? bmHi : bmLo;
    int depth = pass ? K : K - 1;
    // groups of identical bitmaps
    vector<int> grp(48, -1), todo;
    for (int c = 0; c < 48; c++) {
      if (grp[c] >= 0) continue;
      grp[c] = c;
      todo.push_back(c);
      for (int d = c + 1; d < 48; d++)
        if (grp[d] < 0 && equal(bm.begin() + c * WORDS, bm.begin() + (c + 1) * WORDS, bm.begin() + d * WORDS)) grp[d] = c;
    }
    vector<int> status(48, -1);  // 0 holds (complete search), 1 fails (bad matching), 2 undecided
    vector<double> secs(48, 0);
    vector<u64> nodes(48, 0), members(48, 0);
    vector<string> badm(48);
    par(todo.size(), 1, [&](size_t a, size_t b, int) {
      for (size_t z = a; z < b; z++) {
        int c = todo[z];
        Search S;
        double t0 = el();
        S.bm = &bm[c * WORDS];
        S.p = c & 1;
        for (int i = 0; i < 24; i++) S.ord[i] = i;
        S.deadline = el() + SEC;
        S.all(B);
        status[c] = S.bad ? 1 : S.over ? 2 : 0;
        secs[c] = el() - t0;
        nodes[c] = S.nodes;
        if (S.bad) {
          char buf[160];
          int n = 0;
          for (int i = 0; i < 12; i++) n += snprintf(buf + n, 160 - n, " %d-%d", S.badS[i], S.badT[i]);
          badm[c] = buf;
        }
      }
    });
    for (int c = 0; c < 48; c++) {
      u64 n = 0;
      for (size_t w = 0; w < WORDS; w++) n += __builtin_popcountll(bm[c * WORDS + w]);
      members[c] = n;
    }
    printf("\nB_%d (%s), %zu distinct bitmaps, search limit %.0f s each:\n", depth, metricName(MET), todo.size(), SEC);
    const char* SN[3] = {"HOLDS (complete search, no bad matching)", "FAILS (bad matching, re-counted)", "UNDECIDED (time limit)"};
    for (int o = 0; o < 48; o++) {
      if (orbit[o] != o) continue;
      set<int> st;
      for (int d = 0; d < 48; d++)
        if (orbit[d] == o) st.insert(status[grp[d]]);
      printf("  orbit %2d (%s): %s%s\n", o, colName(o).c_str(), st.size() == 1 ? SN[*st.begin()] : "MIXED", st.size() == 1 ? "" : " (!)");
      for (int d = 0; d < 48; d++)
        if (orbit[d] == o && grp[d] == d)
          printf("      group %s: %llu wing sets, %s, %.1f s, %llu nodes%s%s\n", colName(d).c_str(), (unsigned long long)members[d],
                 SN[status[d]], secs[d], (unsigned long long)nodes[d], status[d] == 1 ? ", matching" : "", badm[d].c_str());
    }
    int nh = 0, nf = 0, nu = 0;
    for (int c = 0; c < 48; c++) (status[grp[c]] == 0 ? nh : status[grp[c]] == 1 ? nf : nu)++;
    printf("  B_%d summary (%s): of 48 columns %d hold, %d fail, %d undecided\n", depth, metricName(MET), nh, nf, nu);
  }
  printf("done (%.0fs, %.2f GB)\n", el(), footprint() / 1e9);
}
