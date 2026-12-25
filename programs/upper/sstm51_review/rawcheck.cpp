// rawcheck.cpp -- stage 1' distances without tables (raw.h) against scan.cpp.
//   rawcheck GOAL DEPTH SAMPLE N MAXD     GOAL = p12 | zeta | @classfile; DEPTH = radius of the ball around the goals; SAMPLE = OUT.sample of "scan layers";
//                                         the first N states are redone: exact distance if at most MAXD, else "more than MAXD"
//   rawcheck GOAL DEPTH LIST classes MAXD  LIST = classes "a a1 b p" of "scan cover": how many classes and raw states are within MAXD, and how many are not
#include "raw.h"
#include "st1.h"
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  memoryCap(4.5);
  REQ(ac == 6, "usage: see the head of rawcheck.cpp");
  buildCols(), buildKeys();
  const string s = av[1];
  const int depth = atoi(av[2]), maxD = atoi(av[5]);
  for (int i = 0; i < 2000; i++) { static std::mt19937_64 r(5); u64 k = 0; int o[24]; for (int j = 0; j < 24; j++) o[j] = j; std::shuffle(o, o + 24, r); for (int j = 0; j < 24; j++) k |= (u64)(j < 4 ? 0 : j < 8 ? 1 : j < 16 ? 2 : 3) << (2 * o[j]); k |= (r() & 1) << 48; REQ(confKey(ofKey(k)) == k, "keys"); for (int u = 0; u < 36; u++) REQ(mvKey(k, u) == confKey(moveConf(ofKey(k), u)), "moves on keys"); }
  vector<u64> goals;
  {
    const Goals g = s == "p12" ? goalsP12() : s == "zeta" ? goalsZeta() : goalsList(s.c_str() + 1);
    for (int X = 0; X < 3; X++) for (u32 q = 0; q < NCOL; q++) if (g.col[q]) {  // the column seen on z, turned back to the axis X
      const SetMap& h = SX[symInv[toZ[X]]];
      const Conf c{h(axisMask(2)), h(colF(q)), h(colC(q)), (int)(q & 1)};
      REQ(axisOf(c.a) == X, "axis");
      goals.push_back(confKey(c));
    }
  }
  RawBall B;
  B.build(goals, depth);
  printf("goal set %s: raw layers from plain breadth-first search:", s.c_str());
  for (u64 n : B.layers) printf(" %llu", n);
  printf("   %.0f s, %.2f GB\n", secs(), footprintBytes() / 1e9);
  if (!strcmp(av[4], "classes")) {
    vector<Conf> v;
    FILE* f = fopen(av[3], "r");
    REQ(f, "list");
    { Conf c; while (fscanf(f, "%u %u %u %d", &c.a, &c.a1, &c.b, &c.p) == 4) v.push_back(c); }
    fclose(f);
    std::atomic<u64> in(0), inRaw(0), out(0), outRaw(0);
    parallel(v.size(), 1, [&](size_t i, int) {
      vector<u8> w;
      std::set<u64> orb;  // the raw states of the class
      for (int g = 0; g < 48; g++) for (int e = 0; e < 4; e++) { Conf d{SX[g](v[i].a), SX[g](v[i].a1), SX[g](v[i].b), v[i].p}; if (e & 1) d.a1 ^= d.a; if (e & 2) d.b = FULL24 ^ d.a ^ d.b; orb.insert(confKey(d)); }
      if (B.exact(confKey(v[i]), maxD, w) >= 0) in++, inRaw += orb.size(); else out++, outRaw += orb.size();
    });
    printf("%zu classes: within %d: %llu classes, %llu raw states;  farther: %llu classes, %llu raw states   %.0f s, peak %.2f GB\n", v.size(), maxD, in.load(), inRaw.load(), out.load(), outRaw.load(), secs(), gPeak / 1e9);
    return 0;
  }
  struct Smp { Conf c; int d; };
  vector<Smp> v;
  FILE* f = fopen(av[3], "r");
  REQ(f, "sample");
  { Smp x; while ((int)v.size() < atoi(av[4]) && fscanf(f, "%u %u %u %d %d", &x.c.a, &x.c.a1, &x.c.b, &x.c.p, &x.d) == 5) v.push_back(x); }
  fclose(f);
  std::mutex mu;
  std::map<int, int> h;
  int beyond = 0;
  parallel(v.size(), 1, [&](size_t i, int) {
    vector<u8> w;
    const int d = B.exact(confKey(v[i].c), maxD, w);
    if (d >= 0) {  // play the word on the three sets
      Conf c = v[i].c;
      for (u8 u : w) c = moveConf(c, u);
      REQ((int)w.size() == d && B.dist(confKey(c)) == 0, "the word does not end in a goal");
    }
    REQ(d >= 0 ? d == v[i].d : v[i].d > maxD, "state %u %u %u %d: distance %d here, %d in the table", v[i].c.a, v[i].c.a1, v[i].c.b, v[i].c.p, d, v[i].d);
    std::lock_guard<std::mutex> g(mu);
    if (d >= 0) h[d]++; else beyond++;
  });
  printf("RAWCHECK PASSED: %zu random states have the same distance as in the table; by distance:", v.size());
  for (auto& x : h) printf(" %d: %d", x.first, x.second);
  printf("; more than %d: %d   %.0f s, peak %.2f GB\n", maxD, beyond, secs(), gPeak / 1e9);
}
