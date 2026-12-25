// pairs_test.cpp -- tests of pairs.h.
// 1. N = 8, 12, 16: random complement-closed families U, both parities; the search must agree with a list of ALL pairings, each judged from the
//    definition (105, 10,395 and 2,027,025 pairings).  Densities are chosen so that both answers occur.
// 2. N = 24: U = random family (density 0.05, 0.4, 0.7) + the 2048 legal sets of a planted pairing: the search must find a bad pairing.  With one
//    legal set and its complement removed again it must find none.
#include "pairs.h"
struct AllPairings {  // brute force
  int N;
  const vector<u64>& U;
  int p;
  int X[12], Y[12];
  u64 bad = 0, all = 0;
  bool inU(u32 m) const { return U[m >> 6] >> (m & 63) & 1; }
  void rec(u32 freeSet, int k) {
    if (!freeSet) {
      all++;
      const int h = N / 2;
      const int s0 = PairSearch::sign(X, Y, h);
      for (int c = 0; c < 1 << h; c++) {
        if ((s0 ^ (__builtin_popcount(c) & 1)) != p) continue;
        u32 m = 0;
        for (int i = 0; i < h; i++) m |= 1u << (c >> i & 1 ? Y[i] : X[i]);
        if (!inU(m)) return;
      }
      bad++;
      return;
    }
    const int x = __builtin_ctz(freeSet);
    for (u32 r = freeSet & (freeSet - 1); r; r &= r - 1) X[k] = x, Y[k] = __builtin_ctz(r), rec(freeSet & ~(1u << x) & ~(r & -r), k + 1);
  }
};
int main() {
  memoryCap(1.0);
  buildGeo();
  std::mt19937_64 rng(5116);
  auto close = [](vector<u64>& U, int N) { const u32 all = (N == 32 ? ~0u : (1u << N) - 1); for (u32 m = 0; m <= all; m++) if (U[m >> 6] >> (m & 63) & 1) U[(all ^ m) >> 6] |= 1ull << ((all ^ m) & 63); };
  // densities around the point where about one bad pairing is expected, so that both answers are common; cases run in parallel
  struct T { int N, cases; double lo, hi; };
  for (const T& t : {T{8, 40000, 0.10, 0.60}, T{12, 4000, 0.40, 0.75}, T{16, 120, 0.72, 0.85}}) {
    std::atomic<long> good(0), bad(0), badPairings(0);
    std::atomic<u64> pairings(0);
    parallel(t.cases, 1, [&](size_t c, int) {
      std::mt19937_64 r2(5116 + 1000003ull * t.N + c);
      const double d = t.lo + (t.hi - t.lo) * (r2() % 1000) / 999.0;
      vector<u64> U((size_t)1 << (t.N - 6), 0);
      for (u32 m = 0; m < 1u << t.N; m++) if (__builtin_popcount(m) == t.N / 2 && (m >> (t.N - 1) & 1) && r2() % 1000000 < d * 1e6) U[m >> 6] |= 1ull << (m & 63);
      close(U, t.N);
      const int p = c & 1;
      AllPairings b{t.N, U, p, {}, {}, 0, 0};
      b.rec((1u << t.N) - 1, 0);
      pairings = b.all;
      PairSearch ps(t.N);
      const bool ok = ps.run(U.data(), p);
      REQ(ok == (b.bad == 0) && !ps.over, "N = %d case %zu: search says %d, brute force finds %llu bad pairings", t.N, c, ok, b.bad);
      (ok ? good : bad)++, badPairings += b.bad;
    });
    printf("N = %2d: %d random families, all %llu pairings each: search and brute force agree (%ld without a bad pairing, %ld with, %ld bad pairings in all)   %.1f s\n", t.N, t.cases, pairings.load(), good.load(), bad.load(), badPairings.load(), secs());
    fflush(stdout);
  }
  // N = 24
  std::atomic<int> found(0), cleaned(0), cleanedTotal(0);
  parallel(60, 1, [&](size_t c, int) {
    std::mt19937_64 rng(777 + c);
    const double d = c < 20 ? 0.05 : c < 40 ? 0.4 : 0.7;
    SetBits U(SBW, 0);
    for (u32 m = 1u << 23; m < 1u << 24; m++) if (__builtin_popcount(m) == 12 && rng() % 1000000 < d * 1e6) sbPut(U, m), sbPut(U, FULL24 ^ m);
    int o[24], X[12], Y[12];
    for (int i = 0; i < 24; i++) o[i] = i;
    std::shuffle(o, o + 24, rng);
    for (int k = 0; k < 12; k++) X[k] = o[2 * k], Y[k] = o[2 * k + 1];
    const int p = c & 1, s0 = PairSearch::sign(X, Y, 12);
    vector<u32> legal;
    for (int e = 0; e < 4096; e++) if ((s0 ^ (__builtin_popcount(e) & 1)) == p) { u32 m = 0; for (int k = 0; k < 12; k++) m |= 1u << (e >> k & 1 ? Y[k] : X[k]); legal.push_back(m), sbPut(U, m); }
    REQ(legal.size() == 2048, "legal sets");
    PairSearch ps;
    REQ(!ps.run(U.data(), p) && ps.found, "planted bad pairing not found, case %zu", c);
    found++;
    // take one legal set and its complement away: the planted pairing is no longer bad, and at these densities no other pairing can be
    const u32 m = legal[rng() % 2048];
    U[m >> 6] &= ~(1ull << (m & 63)), U[(FULL24 ^ m) >> 6] &= ~(1ull << ((FULL24 ^ m) & 63));
    cleanedTotal++;
    if (ps.run(U.data(), p)) cleaned++;
    REQ(!ps.over, "limit");
  });
  printf("N = 24: planted bad pairing found in %d of 60 cases; after removing one legal set and its complement none is left in %d of %d\n", found.load(), cleaned.load(), cleanedTotal.load());
  REQ(found == 60 && cleaned == cleanedTotal, "planted cases");
  printf("PAIRS TEST PASSED  %.1f s\n", secs());
}
