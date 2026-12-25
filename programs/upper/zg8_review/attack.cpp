// attack.cpp -- tries to break the good list: annealing over wing pairings M, minimising the number of legal labellings that finish stage 2 within 8.
// A value of 0 for a class of the list would refute it.  Classes known to be bad serve as a control: there the value 0 has to be found.
//   attack RESULTFILE RESULT COUNT ORDER STEPS SEED [OUT]
//      RESULTFILE, RESULT  classes with this result in a file of prove.cpp (0 good, 1 bad), or "author:CLASSFILE:MAP" (covered classes)
//      ORDER    low: the COUNT classes with the smallest reach sets (fifth.. column of the file, or computed), rand: random ones
//      OUT      the hardest pairings: "k p value x1-y1 ... x12-y12", for replay
#include "goodlist.h"
#include "pairing.h"
using namespace zr;
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  REQ(ac >= 7, "usage: see the head of attack.cpp");
  capMemory(1.9);
  buildGeometry();
  buildColumns();
  const int want = atoi(av[2]);
  vector<int> cls;
  if (want == 0) cls = readGoodList(av[1]);
  else {
    FILE* f = fopen(av[1], "r");
    REQ(f, "cannot read %s", av[1]);
    char line[600];
    int k, h, r;
    while (fgets(line, sizeof line, f))
      if (sscanf(line, "%d %d %d", &k, &h, &r) == 3 && r == want) cls.push_back(k);
    fclose(f);
  }
  const size_t n = std::min((size_t)atol(av[3]), cls.size());
  const long steps = atol(av[5]);
  const u64 seed = atoll(av[6]);
  Ball B;
  getBall(B, 5);
  Reach R3(B, 3);
  printf("%zu classes, ball ready (%.0f s)\n", cls.size(), secs());
  std::mt19937_64 rng(seed);
  std::shuffle(cls.begin(), cls.end(), rng);
  if (!strcmp(av[4], "low")) {  // smallest reach sets first; sizes from reach8.txt if ZR_REACH names it
    const char* fn = getenv("ZR_REACH");
    REQ(fn, "ORDER low needs ZR_REACH = reach8.txt");
    std::map<int, u64> size;
    FILE* f = fopen(fn, "r");
    REQ(f, "cannot read %s", fn);
    int k;
    u64 s;
    while (fscanf(f, "%d %*s %*s %*d %*d %llu", &k, &s) == 2) size[k] = s;
    fclose(f);
    std::stable_sort(cls.begin(), cls.end(), [&](int a, int b) { return size.at(a) < size.at(b); });
  }
  cls.resize(n);
  FILE* o = ac > 7 ? fopen(av[7], "w") : nullptr;
  std::mutex mu;
  vector<int> best(n);
  vector<double> share(n);
  parFor(n, 1, [&](size_t i, int) {
    static thread_local Bits R(BITW);
    const u32 q = KL[cls[i]].rep;
    const int p = q & 1;
    R3(q, R);
    share[i] = count(R) / 2704156.0;
    std::mt19937_64 r(seed * 1000003 + cls[i]);
    Match M, MB;
    int fb = 1 << 30;
    // value of a pairing: legal labellings in R.  Gray code over the 4,096 choices; the sign flips with every exchange.
    auto value = [&](const Match& m) {
      u32 S = 0;
      for (int e = 0; e < 12; e++) S |= 1u << m.x[e];
      u32 d[12];
      for (int e = 0; e < 12; e++) d[e] = 1u << m.x[e] | 1u << m.y[e];
      int sg = labelSign(m.x, m.y), v = 0;
      for (u32 c = 0;;) {
        if (sg == p) v += has(R, S);
        if (++c == 4096) break;
        S ^= d[__builtin_ctz(c)], sg ^= 1;
      }
      return v;
    };
    const int starts = 4;
    for (int st = 0; st < starts && fb; st++) {
      vector<u8> pl(24);
      for (int j = 0; j < 24; j++) pl[j] = j;
      if (st % 2 == 0) std::shuffle(pl.begin(), pl.end(), r);  // every other start: the home pairing
      for (int e = 0; e < 12; e++) M.x[e] = st % 2 ? e : pl[2 * e], M.y[e] = st % 2 ? e + 12 : pl[2 * e + 1];
      int f = value(M);
      if (f < fb) fb = f, MB = M;
      const long N = steps / starts;
      for (long s = 0; s < N && fb; s++) {
        const double T = 0.12 * pow(0.004 / 0.12, (double)s / N);  // on the logarithm of the value
        Match m = M;
        const int a = r() % 12, b = (a + 1 + r() % 11) % 12;
        if (r() & 1) std::swap(m.y[a], m.y[b]);
        else std::swap(m.x[a], m.y[b]);
        const int g = value(m);
        if (g <= f || (double)(r() >> 11) * 0x1p-53 < exp(-(log(g + 1.0) - log(f + 1.0)) / T)) M = m, f = g;
        if (f < fb) fb = f, MB = M;
      }
    }
    // the best value from the definition
    vector<u32> L;
    legalSets(MB, p, L);
    int v = 0;
    for (u32 S : L) v += has(R, S);
    REQ(L.size() == 2048 && v == fb, "class %d: value %d, by the definition %d", cls[i], fb, v);
    best[i] = fb;
    if (o) {
      std::lock_guard<std::mutex> g(mu);
      fprintf(o, "%d %d %d", cls[i], p, fb);
      for (int e = 0; e < 12; e++) fprintf(o, " %d-%d", MB.x[e], MB.y[e]);
      fprintf(o, "\n");
    }
  });
  if (o) fclose(o);
  int zero = 0, lo = 1 << 30, at = -1;
  for (size_t i = 0; i < n; i++) {
    zero += best[i] == 0;
    if (best[i] < lo) lo = best[i], at = i;
  }
  vector<int> s = best;
  std::sort(s.begin(), s.end());
  printf("ATTACK on %zu classes with result %d (%s), %ld pairings each: value 0 in %d classes; smallest value %d (class %d, share %.2f%%), median %d\n", n, want, av[4], steps, zero, lo, cls[at], 100 * share[at], s[n / 2]);
  printf("smallest values:");
  for (size_t i = 0; i < std::min<size_t>(n, 20); i++) printf(" %d", s[i]);
  printf("\n(%.0f s, peak %.2f GB)\n", secs(), peakBytes / 1e9);
}
