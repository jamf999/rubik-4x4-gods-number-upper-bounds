// coverz_desc.cpp -- the exact labelling test of ../../merge12/coverz.cpp (included, main renamed), driven in DESCENDING order of the
// reached share, with a node limit per column class, a time budget, and one result line per class written as it finishes (resumable).
// Used for stage 2 from all 70 F/B patterns: BTM ext47 at depth 8 and SSTM ext at depth 9.  Classes are tried from the likeliest to pass down; a class that is not proved
// covered within the limits counts as NOT good (conservative: it is simply not used as a stage-2 start).
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/pilot_bin/coverz_desc" coverz_desc.cpp
//   S2_ALLFB=1 S2_DIR=<dir with R_<metric>_<design>_all_<D>.bin> S2_THREADS=6 S2_CAP_GB=6.5 S2_NODES=<per class> S2_SECONDS=<budget> \
//     nice -n 10 coverz_desc <metric 0..2> <design> <D> <out.txt>
// Output lines:  CLASS k c i p size share status nodes seconds      (status: covered | bad | undecided)
#define main coverz_main
#include "../../merge12/coverz.cpp"
#undef main

int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  CHECK(ac == 5, "usage: coverz_desc METRIC DESIGN D out.txt");
  CHECK(ALLFB, "set S2_ALLFB=1");
  int met = atoi(av[1]), des = -1;
  for (int i = 0; i < 4; i++)
    if (!strcmp(av[2], DESN[i])) des = i;
  CHECK(met >= 0 && met < 3 && des >= 0, "metric 0..2, design old2, old4, ext or ext47");
  int d = atoi(av[3]);
  string out = av[4];
  startWatchdog();
  Model M(met, (Design)des);
  Cols C(M);
  string dir = getenv("S2_DIR") ? getenv("S2_DIR") : ".";
  Table t(M, dir, d);
  vector<u32> B = ballots();
  u64 lim = getenv("S2_NODES") ? (u64)atof(getenv("S2_NODES")) : 2000000000ull;
  // classes already done (resume)
  set<int> done0;
  {
    FILE* f = fopen(out.c_str(), "r");
    if (f) {
      char line[512];
      while (fgets(line, sizeof line, f)) {
        int k;
        if (sscanf(line, "CLASS %d", &k) == 1) done0.insert(k);
      }
      fclose(f);
    }
  }
  // reached shares exactly as coverz.cpp computes them
  vector<pair<double, int>> todo;
  for (size_t k = 0; k < C.cl.size(); k++) todo.push_back({0, (int)k});
  {
    vector<vector<u64>> z(T, vector<u64>((size_t)M.NC * C.nf * 2, 0));
    par(M.NR, [&](size_t a, size_t b, int th) {
      for (size_t r = a; r < b; r++)
        for (size_t q = 0; q < z[th].size(); q++) z[th][q] += t.bit(r, q) ? M.orb[r] : 0;
    });
    for (auto& x : todo) {
      auto& k = C.cl[x.second];
      for (int a = 0; a < 32; a++)
        for (int th = 0; th < T; th++) x.first += z[th][C.act[a][k.c * C.nf + k.i] * 2 + k.p] / 32.0 / 2704156;
    }
    sort(todo.begin(), todo.end(), [](auto& x, auto& y) { return x.first > y.first || (x.first == y.first && x.second < y.second); });
  }
  vector<pair<double, int>> run;
  for (auto& x : todo)
    if (!done0.count(x.second)) run.push_back(x);
  printf("%s %s depth %d: %zu column classes, %zu already in %s, %zu to do; shares %.4f%% .. %.4f%%; node limit %.3g per class, "
         "deadline %.0f s, %d threads\n", METN[met], DESN[des], d, C.cl.size(), done0.size(), out.c_str(), run.size(), 100 * todo[0].first,
         100 * todo.back().first, (double)lim, DEADLINE, T);
  FILE* fo = fopen(out.c_str(), "a");
  CHECK(fo, "cannot write %s", out.c_str());
  mutex mu;
  int cov = 0, badc = 0, open = 0, skipped = 0, nd = 0;
  double next = 60;
  par(run.size(), [&](size_t a, size_t b, int) {
    static thread_local unique_ptr<Search> S;
    if (!S) S.reset(new Search(M, lim));
    for (size_t z = a; z < b; z++) {
      auto& k = C.cl[run[z].second];
      double t0 = el();
      if (t0 > DEADLINE) {
        lock_guard<mutex> g(mu);
        skipped++;
        continue;
      }
      S->load(t, C, k);
      CHECK(fabs(S->density - run[z].first) < 1e-9, "reached share");
      for (int i = 0; i < 24; i++) S->ord[i] = i;
      if (S->density < 0.8) S->tune(B, 16, 250);
      S->all(B);
      double dt = el() - t0;
      lock_guard<mutex> g(mu);
      (S->bad ? badc : S->over ? open : cov)++;
      nd++;
      fprintf(fo, "CLASS %d %d %d %d %d %.6f %s %llu %.2f\n", run[z].second, k.c, k.i, k.p, k.size, 100 * S->density,
              S->bad ? "bad" : S->over ? "undecided" : "covered", (unsigned long long)S->nodes, dt);
      fflush(fo);
      if (el() > next) {
        next = el() + 60;
        printf("   %d of %zu classes: %d covered, %d bad, %d undecided; share now %.4f%%  (%.0f s, %.2f GB)\n", nd, run.size(), cov, badc, open,
               100 * run[z].first, el(), peakMem / 1e9);
      }
    }
  }, 1);
  fclose(fo);
  printf("RESULT %s %s depth %d (this run): %d covered, %d bad, %d undecided, %d not started (deadline) | %.0f s, peak %.2f GB\n", METN[met],
         DESN[des], d, cov, badc, open, skipped, el(), peakMem / 1e9);
}
