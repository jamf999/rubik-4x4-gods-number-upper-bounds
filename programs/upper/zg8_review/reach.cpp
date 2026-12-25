// reach.cpp -- how many of the 2,704,156 wing sets of every start column lie within 8 stage 2 moves?  My search against the author's numbers.
//   reach MAP CLASSFILE GOODBITS OUT        all 30,472 column classes, about a minute; OUT: "class rep(C F p) size count"
// Compared: (a) raw layers 0..5; (b) the sums over all columns and over the columns with one of the 12 patterns, from logs/s2z_btm_all8.log; (c) the share of every class in
//   the author's class file, exactly; (d) the author's good table = the union of the author's covered classes, a union of whole classes of mine.
// Self-tests: words with and without the symmetry reduction, closure of the reach sets under the complement of S, a step recursion on random columns.
#include "stage2.h"
using namespace zr;
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  capMemory(1.9);
  REQ(ac == 5, "usage: reach MAP CLASSFILE GOODBITS OUT");
  buildGeometry();
  buildColumns();
  printf("%zu column classes, %d raw columns\n", KL.size(), NQ);
  REQ(KL.size() == 30472, "the author has 30,472 classes");
  Ball B;
  buildBall(B, 5, true);
  const u64 want[6] = {48, 288, 5904, 121216, 2451128, 53997944};  // logs/s2z_btm_all8.log
  for (int d = 0; d <= 5; d++) REQ(B.layer[d] == want[d], "layer %d: %llu, the author has %llu", d, B.layer[d], want[d]);
  printf("raw layers 0..5 equal the author's: 48 288 5,904 121,216 2,451,128 53,997,944\n");
  printf("ball stored: %.2f GB\n", footprintBytes() / 1e9);
  Reach R3(B, 3), R2(B, 2);
  auto R3p = std::make_unique<Reach>(B, 3, false);
  Reach& R3all = *R3p;
  printf("words of at most 3 moves: %zu different products, %zu up to a symmetry at the end; of at most 2: %zu  (%.0f s, %.2f GB)\n", R3all.W.size(), R3.W.size(), R2.W.size(), secs(), footprintBytes() / 1e9);
  // self-tests on random columns
  {
    std::mt19937 rng(5);
    vector<u32> qs;
    for (int i = 0; i < 24; i++) qs.push_back(rng() % NQ);
    std::atomic<int> okA(0), okB(0), okC(0);
    parFor(qs.size(), 1, [&](size_t i, int) {
      Bits a(BITW), b(BITW), c(BITW), e(BITW, 0);
      R3(qs[i], a), R3all(qs[i], b);
      REQ(a == b, "the symmetry reduction of the words changes a reach set");
      okA++;
      for (u32 s = 0; s <= FULL; s++) REQ(has(a, s) == has(a, s ^ FULL), "a reach set is not closed under the complement");
      okB++;
      R2(qs[i], e);  // D <= 8 iff one move leads to D <= 7
      for (int m : MV2) {
        R2(qMap(qs[i], MVC[m], MV[m].odd), c);
        const SetMap f(inverse(MV[m].w));
        for (size_t w = 0; w < BITW; w++)
          for (u64 v = c[w]; v; v &= v - 1) put(e, f(w * 64 + __builtin_ctzll(v)));
      }
      REQ(e == a, "one move + 7 is not 8");
      okC++;
    });
    printf("self-tests on %d random columns: all words = words up to symmetry; closed under the complement of S; one move + (within 7) = within 8  (%.0f s)\n", okA.load(), secs());
    REQ(okA == 24 && okB == 24 && okC == 24, "self-tests");
  }
  R3p.reset();
  vector<u64> n(KL.size());
  vector<Bits> buf(nThreads(), Bits(BITW));
  parFor(KL.size(), 4, [&](size_t k, int t) {
    R3(KL[k].rep, buf[t]);
    n[k] = count(buf[t]);
  });
  u64 all = 0, start = 0;
  FILE* o = fopen(av[4], "w");
  REQ(o, "cannot write %s", av[4]);
  for (size_t k = 0; k < KL.size(); k++) {
    const u32 q = KL[k].rep;
    all += n[k] * KL[k].size;
    if (isP12(qF(q))) start += n[k] * KL[k].size;
    fprintf(o, "%zu %06x %02x %d %d %llu\n", k, qC(q), qF(q), q & 1, KL[k].size, n[k]);
  }
  fclose(o);
  printf("within 8 moves: %llu raw states in all (author: 414403404712), %llu of them start states with one of the 12 patterns (author: 17.221027%%, mine %.6f%%)  (%.0f s, %.2f GB)\n", all, start,
         100.0 * start / (2704156.0 * NC * 2 * 12), secs(), footprintBytes() / 1e9);
  REQ(all == 414403404712ull, "sum over all columns");
  REQ(start == 143840297360ull, "sum over the start columns");
  // the author's class file and good table
  Up4Map M(av[1]);
  auto A = readAuthorClasses(av[2], M);
  u64 entries;
  auto good = readGoodBits(av[3], M, entries);
  vector<char> st(KL.size(), '-');
  int eq = 0, cnt[3] = {0, 0, 0};
  double worst = 0;
  for (auto& a : A) {
    const int k = klassOf[a.q];
    REQ(st[k] == '-', "two of the author's classes in one of mine");
    st[k] = a.st;
    cnt[a.st == 'c' ? 0 : a.st == 'b' ? 1 : 2]++;
    REQ(KL[k].size == 4 * a.size, "class size");
    const double theirs = a.share / 100 * 2704156;
    worst = std::max(worst, fabs(theirs - n[k]));
    REQ(fabs(theirs - n[k]) < 0.02, "class %d: the author's share means %.3f sets, I find %llu", a.k, theirs, n[k]);
    eq++;
  }
  printf("author's class file: %zu classes (%d covered, %d bad, %d undecided); the number of sets within 8 is the same in all %d (largest rounding %.3f)\n", A.size(), cnt[0], cnt[1], cnt[2], eq, worst);
  u64 raw = 0;
  for (u32 q = 0; q < (u32)NQ; q++) REQ(good[q] == (st[klassOf[q]] == 'c'), "the good table and the covered classes differ at column %u", q), raw += good[q];
  printf("author's good table: %llu entries = exactly the columns of the %d covered classes; bad, undecided and untested classes (%d) are not in it\n", raw, cnt[0], (int)KL.size() - cnt[0]);
  double lo = 1, hi = 0;
  for (size_t k = 0; k < KL.size(); k++)
    if (st[k] == 'c') lo = std::min(lo, n[k] / 2704156.0), hi = std::max(hi, n[k] / 2704156.0);
  printf("shares of the covered classes: %.4f%% to %.4f%%\n", 100 * lo, 100 * hi);
  printf("REACH PASSED (%.0f s, peak %.2f GB)\n", secs(), peakBytes / 1e9);
}
