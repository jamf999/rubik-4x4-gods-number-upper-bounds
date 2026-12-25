// attack.cpp -- tries to refute "every pairing has a legal set within 9 moves" by a local search (climb.h), without the complete search of pairs.h.
//   attack LIST NCLASS STARTS SEED OUT      classes of LIST (first number of a line): the NCLASS/2 first ones and as many random others
// For the control, LIST = the classes with a bad pairing: how often does the local search find one?
#include "climb.h"
#include "cols.h"
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  memoryCap(2.0);
  REQ(ac == 6, "usage: see the head of attack.cpp");
  buildCols(), buildBall5();
  vector<int> v;
  FILE* f = fopen(av[1], "r");
  REQ(f, "LIST");
  char l[1024];
  while (fgets(l, sizeof l, f)) v.push_back(atoi(l));
  fclose(f);
  const size_t n = std::min<size_t>(atoi(av[2]), v.size());
  std::mt19937_64 r0(atoi(av[4]));
  std::shuffle(v.begin() + n / 2, v.end(), r0);
  v.resize(n);
  vector<SetBits> R(nThreads(), SetBits(SBW));
  vector<Puller> P(nThreads());
  vector<int> least(n);
  std::atomic<u64> tried(0);
  parallel(n, 1, [&](size_t i, int t) {
    std::mt19937_64 r(atoi(av[4]) * 1000 + i);
    P[t].reach(CC[v[i]].rep, 9, R[t]);
    least[i] = 4096;
    for (int s = 0; s < atoi(av[3]) && least[i]; s++) { int x; const Pairing m = hardPairing(R[t], CC[v[i]].rep & 1, r, 1, x); (void)m; least[i] = std::min(least[i], x), tried++; }
  });
  f = fopen(av[5], "w");
  REQ(f, "OUT");
  for (size_t i = 0; i < n; i++) fprintf(f, "%d %d\n", v[i], least[i]);
  fclose(f);
  const size_t zero = std::count(least.begin(), least.end(), 0);
  std::sort(least.begin(), least.end());
  printf("ATTACK: %zu classes, %llu local searches: a pairing without a legal set within 9 found in %zu; fewest legal sets otherwise %d (of 2048), median %d   %.0f s, peak %.2f GB\n", n, tried.load(), zero, zero < n ? least[zero] : -1, least[n / 2], secs(), gPeak / 1e9);
}
