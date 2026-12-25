// scan.cpp -- exact stage 1' layers, and the exact set of classes that no route covers.
//   scan layers GOAL OUT [NSAMPLE SEED]   layers of one goal set until every state is reached.  OUT: "distance raw-states" lines.  With NSAMPLE it also
//                                         writes OUT.sample: random raw states "a a1 b p distance" (rawcheck.cpp redoes them without tables)
//   scan layers GOAL OUT LIST             the same, and OUT.sample = the distances of the classes "a a1 b p" of the file LIST
//   scan cover ROUTES OUT [NSAMPLE SEED]  ROUTES = GOAL:LIMIT,GOAL:LIMIT,...   a class is covered for pair P iff for some route the distance of P to
//                                         its goal is at most LIMIT.  OUT: uncovered classes "a a1 b p" (my numbering).  OUT.sample: random raw states
//                                         "a a1 b p covered(0/1)" for pair a alone
//   GOAL = p12 | zeta | @FILE (class numbers of cols.h, one per line)
// A position has three pairs a, b, c.  A class fixes the spots of a, b, c, the colours inside a and the wing parity, but not the colours inside b and
// c, which vary independently.  So a class is covered (every position of it has a route for one of its pairs) iff
//     a1 is covered with P = a,   or all 35 colour splits of b are covered with P = b,   or all 35 splits of c with P = c.
#include "st1.h"
static Goals goalsOf(const string& s) { if (s == "p12") return goalsP12(); if (s == "zeta") return goalsZeta(); REQ(s[0] == '@', "goal %s", s.c_str()); return goalsList(s.c_str() + 1); }
struct Smp { u32 a, a1, b; int p, d; };
static vector<Smp> randomStates(long n, u64 seed) {
  std::mt19937_64 rng(seed);
  vector<Smp> v;
  for (long i = 0; i < n; i++) {
    int o[24];
    for (int k = 0; k < 24; k++) o[k] = k;
    std::shuffle(o, o + 24, rng);
    Smp s{0, 0, 0, (int)(rng() & 1), -1};
    for (int k = 0; k < 16; k++) { if (k < 8) s.a |= 1u << o[k]; else s.b |= 1u << o[k]; if (k < 4) s.a1 |= 1u << o[k]; }
    v.push_back(s);
  }
  return v;
}
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  memoryCap(3.0);
  REQ(ac >= 4, "usage: see the head of scan.cpp");
  const string mode = av[1];
  buildSt1();
  vector<Smp> smp;
  if (ac > 5) smp = randomStates(atol(av[4]), strtoull(av[5], 0, 10));
  else if (ac > 4) { FILE* f = fopen(av[4], "r"); REQ(f, "LIST"); Smp s{0, 0, 0, 0, -1}; while (fscanf(f, "%u %u %u %d", &s.a, &s.a1, &s.b, &s.p) == 4) smp.push_back(s); fclose(f); REQ(!smp.empty(), "LIST is empty"); }
  std::unique_ptr<Tab> V(new Tab), W(new Tab);
  printf("rows %d, tables of %.3f GB, %d threads\n", NROW, V->len / 1e9, nThreads());
  if (mode == "layers") {
    const Goals g = goalsOf(av[2]);
    printf("goal states: %llu raw\n", addGoals(*V, g));
    FILE* o = fopen(av[3], "w");
    REQ(o, "cannot write");
    u64 old = 0;
    for (int t = 0;; t++) {
      const u64 n = rawIn(*V);
      for (auto& s : smp) if (s.d < 0 && inTab(*V, s.a, s.a1, s.b, s.p)) s.d = t;
      printf("distance %2d: %16llu raw states   (%.0f s, %.2f GB)\n", t, n - old, secs(), footprintBytes() / 1e9);
      fprintf(o, "%d %llu\n", t, n - old);
      old = n;
      if (n == RAWALL) break;
      REQ(t < 20, "layers do not close");
      step(*V, *W);
      std::swap(V, W);
    }
    fclose(o);
    if (!smp.empty()) { o = fopen((string(av[3]) + ".sample").c_str(), "w"); for (auto& s : smp) fprintf(o, "%u %u %u %d %d\n", s.a, s.a1, s.b, s.p, s.d); fclose(o); }
    printf("LAYERS DONE: all %llu raw states reached   %.0f s, peak %.2f GB\n", RAWALL, secs(), gPeak / 1e9);
    return 0;
  }
  REQ(mode == "cover", "mode");
  vector<std::pair<int, Goals>> rt;  // (limit, goals)
  int T = 0;
  {
    string s = av[2];
    for (size_t i = 0; i < s.size();) {
      size_t j = s.find(',', i);
      if (j == string::npos) j = s.size();
      const string x = s.substr(i, j - i);
      const size_t c = x.rfind(':');
      REQ(c != string::npos, "route %s", x.c_str());
      const int L = atoi(x.c_str() + c + 1);
      printf("route %s within %d\n", x.substr(0, c).c_str(), L);
      rt.push_back({L, goalsOf(x.substr(0, c))}), T = std::max(T, L);
      i = j + 1;
    }
  }
  for (int t = 0;; t++) {
    for (auto& r : rt) if (T - r.first == t) printf("step %d: goals of a route with limit %d added: %llu raw states\n", t, r.first, addGoals(*V, r.second));
    if (t == T) break;
    step(*V, *W);
    std::swap(V, W);
    printf("step %d done   (%.0f s, %.2f GB)\n", t + 1, secs(), footprintBytes() / 1e9);
  }
  W.reset();
  const u64 inA = rawIn(*V);
  printf("covered with pair a alone: %llu raw states; not covered with pair a alone: %llu\n", inA, RAWALL - inA);
  std::mutex mu;
  vector<std::array<u32, 4>> out;
  std::atomic<u64> clsA(0), clsBC(0), rawBC(0), cls(0), raw(0);
  parallel(NROW, 4, [&](size_t r, int) {
    const u32 A = repOf[r];
    const u8* w = V->row(r);
    u64 nA = 0, nBC = 0, rBC = 0, nU = 0, rU = 0;
    vector<std::array<u32, 4>> mine;
    for (int c = 0; c < NSP; c++) for (int p = 0; p < 2; p++) {
      const u64 miss = ~cell(w, 2 * c + p) & ALL35;
      if (!miss) continue;
      const u32 b = scatter(mask64[c], FULL24 ^ A), cc = FULL24 ^ A ^ b;
      const bool sw = colourings(*V, b, A, p) == ALL35 || colourings(*V, cc, A, p) == ALL35;
      for (int s = 0; s < 35; s++) if (miss >> s & 1) {
        const u32 a1 = scatter(mask35[s], A);
        // a class = an orbit of (c, s) under the stabiliser of A; it is counted at its least member
        bool least = true;
        for (int g : stabOf[r]) { const int c2 = split64[gather(SX[g](b), FULL24 ^ A)], s2 = split35[gather(SX[g](a1), A)]; if (std::make_pair(c2, s2) < std::make_pair(c, s)) { least = false; break; } }
        nA += least;
        const u64 wt = 4ull * orbOf[r];
        if (sw) nBC += least, rBC += wt;
        else { nU += least, rU += wt; if (least) mine.push_back({A, a1, b, (u32)p}); }
      }
    }
    clsA += nA, clsBC += nBC, rawBC += rBC, cls += nU, raw += rU;
    if (mine.empty()) return;
    std::lock_guard<std::mutex> g(mu);
    if (out.size() < 20000000) out.insert(out.end(), mine.begin(), mine.end());
  });
  printf("classes not covered with pair a: %llu; of these covered by switching to pair b or c: %llu (%llu raw)\n", clsA.load(), clsBC.load(), rawBC.load());
  printf("UNCOVERED: %llu classes, %llu raw states   %.0f s, peak %.2f GB\n", cls.load(), raw.load(), secs(), gPeak / 1e9);
  std::sort(out.begin(), out.end());
  FILE* o = fopen(av[3], "w");
  REQ(o, "cannot write");
  if (out.size() == cls) for (auto& x : out) fprintf(o, "%u %u %u %u\n", x[0], x[1], x[2], x[3]);
  else printf("too many classes for a list; only counted\n");
  fclose(o);
  if (!smp.empty()) { o = fopen((string(av[3]) + ".sample").c_str(), "w"); for (auto& s : smp) fprintf(o, "%u %u %u %d %d\n", s.a, s.a1, s.b, s.p, (int)inTab(*V, s.a, s.a1, s.b, s.p)); fclose(o); }
  printf("SCAN DONE\n");
}
