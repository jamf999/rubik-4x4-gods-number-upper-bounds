// ida.cpp -- distances of single stage 1' states by iterative deepening on raw states (ida.h), compared with table.cpp.
//   ida GOODLIST(author:CLASSFILE:MAP or result file of prove.cpp) SAMPLES FROM COUNT       lines FROM .. FROM + COUNT - 1 of samples.txt
//   ida GOODLIST random COUNT SEED     fresh uniform raw states, no table: shares by distance against the exact shares found by table.cpp, and for every
//                                      tenth state the distance of an image under a random symmetry and exchange of colours
#include "ida.h"
#include "goodlist.h"
using namespace zr;
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  REQ(ac == 5, "usage: see the head of ida.cpp");
  capMemory(1.0);
  buildGeometry();
  buildColumns();
  buildStage1();
  setGood(readGoodList(av[1]));
  buildAxisDist(true);
  if (!strcmp(av[2], "random")) {
    static const double RAW[8] = {946836, 5398452, 130846056, 2630421240., 43162918704., 431294304240., 805091724768., 42855087504.};  // table.cpp
    const size_t n = atol(av[3]), CH = 1000;
    const u64 seed = atoll(av[4]);
    std::atomic<long> h[10], images(0);
    for (auto& x : h) x = 0;
    parFor((n + CH - 1) / CH, 1, [&](size_t c, int) {
      std::seed_seq sq{(u32)seed, (u32)(seed >> 32), (u32)c};
      std::mt19937_64 rng(sq);
      Ida I;
      for (size_t i = 0; i < CH; i++) {
        u32 set[3] = {0, 0, 0};  // a, a1, b by drawing spots one after the other
        u32 left = FULL;
        auto draw = [&](u32 from) {
          for (;;) {
            const u32 b = 1u << (rng() >> 32) % 24;
            if (from & b) return b;
          }
        };
        for (int k = 0; k < 8; k++) {
          const u32 b = draw(left);
          left ^= b, set[0] |= b;
          if (k < 4) set[1] |= b;
        }
        for (int k = 0; k < 8; k++) {
          const u32 b = draw(left);
          left ^= b, set[2] |= b;
        }
        const Raw1 s{set[0], set[1], set[2], (int)(rng() >> 40 & 1)};
        const int d = I.solve(s, 7);
        REQ(d >= 0, "%06x %06x %06x %d needs more than 7 turns: the claim is wrong", s.a, s.a1, s.b, s.p);
        h[d]++;
        if (i % 10 == 0) {
          const int g = rng() % 48;
          Raw1 t{SYC[g](s.a), SYC[g](s.a1), SYC[g](s.b), s.p};
          if (rng() >> 33 & 1) t.a1 ^= t.a;
          if (rng() >> 33 & 1) t.b = FULL ^ t.a ^ t.b;
          REQ(I.solve(t, 7) == d, "an image under a symmetry has another distance");
          images++;
        }
      }
    });
    double all = 0, chi = 0, tot = 0;
    for (double r : RAW) all += r;
    REQ(all == 1325171647800., "layer sum");
    for (int d = 0; d < 8; d++) tot += h[d];
    printf("%.0f random states, no table; none needs more than 7 turns; %ld images under symmetries: same distance\n", tot, images.load());
    int cells = 0;
    double lowE = 0, lowO = 0;
    for (int d = 0; d < 8; d++) {
      const double e = tot * RAW[d] / all;
      printf("  %d: %8ld   expected %11.1f\n", d, h[d].load(), e);
      if (d < 3) lowE += e, lowO += h[d];
      if (d == 2) chi += (lowO - lowE) * (lowO - lowE) / lowE, cells++;
      if (d > 2) chi += (h[d] - e) * (h[d] - e) / e, cells++;
    }
    printf("chi square %.2f with %d degrees of freedom (distances 0 to 2 taken together)\nIDA RANDOM PASSED (%.0f s)\n", chi, cells - 1, secs());
    return 0;
  }
  struct L {
    Raw1 s;
    int d;
  };
  vector<L> in;
  FILE* f = fopen(av[2], "r");
  REQ(f, "cannot read %s", av[2]);
  L x;
  while (fscanf(f, "%x %x %x %d %d", &x.s.a, &x.s.a1, &x.s.b, &x.s.p, &x.d) == 5) in.push_back(x);
  fclose(f);
  const size_t from = atol(av[3]), n = std::min((size_t)atol(av[4]), in.size() - std::min(in.size(), from));
  std::atomic<u64> nodes(0);
  std::atomic<int> hist[10];
  for (auto& h : hist) h = 0;
  parFor(n, 1, [&](size_t i, int) {
    Ida I;
    const L& l = in[from + i];
    const int d = I.solve(l.s, 9);
    REQ(d == l.d, "state %zu (%06x %06x %06x %d): %d turns, table %d", from + i, l.s.a, l.s.a1, l.s.b, l.s.p, d, l.d);
    Raw1 s = l.s;
    for (int k = 0; k < d; k++) s = turn(s, I.path[k]);
    REQ(isGoal(s), "the solution does not reach the goal");
    nodes += I.nodes, hist[d]++;
  });
  printf("%zu states from line %zu: the same distance as the table; by distance:", n, from);
  for (int i = 0; i < 10; i++)
    if (hist[i]) printf("  %d: %d", i, hist[i].load());
  printf("\nIDA PASSED  (%.2e nodes, %.0f s)\n", (double)nodes, secs());
}
