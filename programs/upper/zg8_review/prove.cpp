// prove.cpp -- the depth-8 column list: for every class the author calls covered, a complete search that no wing pairing is bad.
//   prove run  MAP CLASSFILE REACHFILE WHICH PART PARTS OUT [LIMIT]   WHICH = covered | bad | undecided | rest (classes missing in the author's file)
//        classes are sorted by share, highest first, and dealt round (class i to part i mod PARTS).  OUT gets one line per class, written when it is finished:
//        "class, author's number, result, nodes, seconds, sets [pairing]"   result 0 = no bad pairing exists, 1 = bad pairing (listed), 2 = node limit.  Finished classes are skipped on a rerun.
//        The number of sets within 8 must equal the one in REACHFILE (reach.cpp), which equals the author's.
//        The search is the fast one (pairfast.h).
//   prove test N SEED              tests of both searches (no files)
//   prove compare MAP K ...        both searches on the classes K (numbers of stage2.h): same result, same nodes at every depth, same bad pairing;
//                                then random pairings made bad inside the good ones of these classes: the search has to find them
#include "pairfast.h"
using namespace zr;

// brute force over all pairings of the free places of a node: calls f for every complete pairing
static void allPairings(const vector<u8>& pl, Match& M, int k, const std::function<void()>& f) {
  if (pl.empty()) return f();
  vector<u8> r(pl.begin(), pl.end() - 1);
  M.x[k] = pl.back();
  for (size_t i = 0; i < r.size(); i++) {
    vector<u8> q;
    for (size_t j = 0; j < r.size(); j++)
      if (j != i) q.push_back(r[j]);
    M.y[k] = r[i];
    allPairings(q, M, k + 1, f);
  }
}
static void test(int N, int seed) {
  const Bits all = allTwelveSets();
  // (1) small cases: k0 pairs fixed, random families A, B on n = 24 - 2 k0 places; the number of bad completions against brute force
  std::atomic<long> cases(0), withBad(0), badTotal(0);
  parFor(60 * N, 1, [&](size_t it, int) {
    std::mt19937_64 rng(seed * 1000003ull + it);
    const int k0 = 6 + it % 4, n = 24 - 2 * k0;  // 12, 10, 8, 6 free places
    PairSearch S;
    S.p = rng() & 1;
    vector<u8> pl(24);
    for (int i = 0; i < 24; i++) pl[i] = i;
    std::shuffle(pl.begin(), pl.end(), rng);
    for (int k = 0; k < k0; k++) S.M.x[k] = pl[n + 2 * k], S.M.y[k] = pl[n + 2 * k + 1];
    for (int i = 0; i < n; i++) S.pl[k0][i] = pl[i];
    // a set is missing from a family with probability rho, tuned so that some cases have bad pairings
    static const double tuned[4] = {0.075, 0.10, 0.17, 0.25};
    const double rho = tuned[it % 4] * (0.6 + (rng() % 1000) / 1000.0);
    std::uniform_real_distribution<> u01(0, 1);
    vector<u8> fa(1 << n, 0), fb(1 << n, 0);
    for (u32 T = 0; T < 1u << n; T++)
      if (__builtin_popcount(T) == n / 2) fa[T] = u01(rng) >= rho, fb[T] = u01(rng) >= rho;
    std::fill(S.A[k0].begin(), S.A[k0].end(), 0), std::fill(S.B[k0].begin(), S.B[k0].end(), 0);
    for (u32 T = 0; T < 1u << n; T++) S.A[k0][T >> 6] |= (u64)fa[T] << (T & 63), S.B[k0][T >> 6] |= (u64)fb[T] << (T & 63);
    std::set<vector<int>> mine, brute;
    auto norm = [&](const Match& M) {
      vector<int> v;
      for (int k = k0; k < 12; k++) v.push_back(std::min(M.x[k], M.y[k]) * 24 + std::max(M.x[k], M.y[k]));
      std::sort(v.begin(), v.end());
      return v;
    };
    S.U = nullptr;
    S.onBad = [&](const Match& M) {
      REQ(mine.insert(norm(M)).second, "a pairing twice");
      return false;
    };
    REQ(S.run(k0) == 0, "run");
    Match M = S.M;
    std::map<int, int> where;
    for (int i = 0; i < n; i++) where[pl[i]] = i;
    allPairings(vector<u8>(pl.begin(), pl.begin() + n), M, k0, [&] {
      const int s = labelSign(M.x, M.y), h = 12 - k0;
      bool bad = true;  // every legal choice on the free pairs: even number of y's in one family, odd in the other
      for (int c = 0; c < 1 << h && bad; c++) {
        u32 T = 0;
        for (int e = 0; e < h; e++) T |= 1u << where[c >> e & 1 ? M.y[k0 + e] : M.x[k0 + e]];
        // legal sets take an even number of y's in all if s = p, an odd number otherwise; the fixed part supplies the parity that is missing
        const bool oddFixed = (__builtin_popcount(c) & 1) ^ (s != S.p);
        bad = oddFixed ? fb[T] : fa[T];
      }
      if (bad) brute.insert(norm(M));
    });
    REQ(mine == brute, "case %zu: the search finds %zu bad pairings, brute force %zu", it, mine.size(), brute.size());
    cases++, withBad += !brute.empty(), badTotal += brute.size();
  });
  printf("small cases: %ld random nodes with 6 to 12 free places: the same bad pairings as brute force (%ld nodes had some, %ld pairings)\n", cases.load(), withBad.load(), badTotal.load());
  REQ(withBad > cases / 10 && withBad < cases, "the small cases do not test both answers");
  // (2) planted pairings in full-size random sets closed under the complement
  std::atomic<long> plantedOk(0), clean(0);
  parFor(N, 1, [&](size_t it, int) {
    std::mt19937_64 rng(seed * 77777ull + it);
    const double share = 0.13 + 0.05 * (it % 8);  // share of sets within reach
    Bits U = all;
    for (u32 s = 0; s < 1u << 23; s++)
      if (__builtin_popcount(s) == 12 && rng() % 1000000 < share * 1e6) U[s >> 6] &= ~(1ull << (s & 63)), U[(s ^ FULL) >> 6] &= ~(1ull << ((s ^ FULL) & 63));
    PairSearch S;
    FastSearch Z;
    auto same = [&](const char* what) {
      for (int k = 0; k <= 12; k++) REQ(S.entered[k] == Z.base.entered[k], "%s: depth %d, %llu nodes, fast search %llu", what, k, S.entered[k], Z.base.entered[k]);
      REQ(S.found == Z.base.found && S.wrongSign == Z.base.wrongSign && S.nodes == Z.base.nodes, "%s: the searches differ", what);
    };
    const int p = rng() & 1;
    REQ(S.search(U, all, p) == 0 && Z.search(U, all, p) == 0, "a random set of share %.2f has a bad pairing", share);  // (expected number: about 1e-60)
    same("random set");
    clean++;
    Match M;
    vector<u8> pl(24);
    for (int i = 0; i < 24; i++) pl[i] = i;
    std::shuffle(pl.begin(), pl.end(), rng);
    for (int e = 0; e < 12; e++) M.x[e] = pl[2 * e], M.y[e] = pl[2 * e + 1];
    vector<u32> L;
    legalSets(M, p, L);
    int before = 0;
    for (u32 s : L) before += !has(U, s);
    REQ(before > 0, "planted pairing was bad already");
    for (u32 s : L) put(U, s);
    std::set<int> want, got;
    for (int e = 0; e < 12; e++) want.insert(std::min(M.x[e], M.y[e]) * 24 + std::max(M.x[e], M.y[e]));
    S.onBad = [&](const Match& m) {
      for (int e = 0; e < 12; e++) got.insert(std::min(m.x[e], m.y[e]) * 24 + std::max(m.x[e], m.y[e]));
      return false;  // go on: it has to be the only one
    };
    REQ(S.search(U, all, p) == 0 && S.found == 1 && got == want, "the planted pairing was not found, or not alone (%llu)", S.found);
    got.clear(), Z.base.onBad = S.onBad;
    REQ(Z.search(U, all, p) == 0 && Z.base.found == 1 && got == want, "fast search: the planted pairing was not found, or not alone (%llu)", Z.base.found);
    same("planted");
    // with one legal set put back within reach the pairing is good again
    const u32 one = L[rng() % L.size()];
    U[one >> 6] &= ~(1ull << (one & 63));
    REQ(S.search(U, all, p) == 0 && S.found == 0, "pairing with one legal set in reach reported as bad");
    U[(one ^ FULL) >> 6] &= ~(1ull << ((one ^ FULL) & 63));  // (the fast search needs a set closed under the complement)
    REQ(S.search(U, all, p) == 0 && S.found == 0 && Z.search(U, all, p) == 0 && Z.base.found == 0, "pairing with two legal sets in reach reported as bad");
    same("two put back");
    put(U, one ^ FULL);
    // the other parity: the planted sets are illegal there
    put(U, one);
    REQ(S.search(U, all, p ^ 1) == 0 && S.found == 0 && Z.search(U, all, p ^ 1) == 0 && Z.base.found == 0, "wrong parity reported as bad");
    same("other parity");
    plantedOk++;
  });
  printf("planted: %ld pairings in random sets with 13%% to 48%% in reach: found, and nothing else; not reported with one or two legal sets in reach or with the other parity\n", plantedOk.load());
  printf("fast search: same nodes at every depth, same pairings in all of these\n");
  printf("PROVE TEST PASSED (%.0f s, peak %.2f GB)\n", secs(), peakBytes / 1e9);
}

int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  capMemory(1.9);
  buildGeometry();
  buildColumns();
  if (ac == 4 && !strcmp(av[1], "test")) return test(atoi(av[2]), atoi(av[3])), 0;
  if (ac >= 4 && !strcmp(av[1], "compare")) {
    Ball B;
    getBall(B, 5);
    Reach R3(B, 3);
    const Bits all = allTwelveSets();
    std::atomic<long> planted(0), made(0);
    parFor(ac - 3, 1, [&](size_t i, int) {
      const int k = atoi(av[3 + i]);
      Bits U(BITW);
      R3(KL.at(k).rep, U);
      const double share = count(U) / 2704156.0;
      for (size_t w = 0; w < BITW; w++) U[w] ^= all[w];
      PairSearch S;
      FastSearch Z;
      const double t0 = secs();
      const int r = S.search(U, all, KL[k].rep & 1);
      const double t1 = secs();
      const int z = Z.search(U, all, KL[k].rep & 1);
      const double t2 = secs();
      REQ(r == z && S.nodes == Z.base.nodes && S.found == Z.base.found && S.wrongSign == Z.base.wrongSign, "class %d: the searches differ", k);
      for (int d = 0; d <= 12; d++) REQ(S.entered[d] == Z.base.entered[d], "class %d: nodes at depth %d", k, d);
      if (r == 1) REQ(!memcmp(&S.M, &Z.base.M, sizeof(Match)), "class %d: different pairings", k);
      printf("class %5d, share %.2f%%: result %d in both, %llu nodes in both; %.2f s, fast %.2f s; depth 4..12:", k, 100 * share, r, S.nodes, t1 - t0, t2 - t1);
      for (int d = 4; d <= 12; d++) printf(" %llu", S.entered[d]);
      printf("\n");
      if (r == 0) {  // a random pairing made bad inside this class: its legal labellings within 8 are declared unreached.  The search has to find it.
        std::mt19937_64 rng(k);
        for (int it = 0; it < 3; it++) {
          Match M;
          vector<u8> pl(24);
          for (int j = 0; j < 24; j++) pl[j] = j;
          std::shuffle(pl.begin(), pl.end(), rng);
          std::set<int> want, got;
          for (int e = 0; e < 12; e++) M.x[e] = pl[2 * e], M.y[e] = pl[2 * e + 1], want.insert(std::min(M.x[e], M.y[e]) * 24 + std::max(M.x[e], M.y[e]));
          vector<u32> L;
          legalSets(M, KL[k].rep & 1, L);
          Bits V = U;
          int n = 0;
          for (u32 s : L) n += !has(V, s), put(V, s);
          const int y = Z.search(V, all, KL[k].rep & 1);
          for (int e = 0; e < 12; e++) got.insert(std::min(Z.base.M.x[e], Z.base.M.y[e]) * 24 + std::max(Z.base.M.x[e], Z.base.M.y[e]));
          REQ(y == 1 && got == want, "class %d: the planted pairing was not found", k);
          planted++, made += n;
        }
      }
    });
    printf("planted in the good ones of these classes: %ld random pairings (%.0f legal labellings within 8 on average, declared unreached): all found\n", planted.load(), (double)made / std::max(1L, planted.load()));
    printf("PROVE COMPARE PASSED (%.0f s, peak %.2f GB)\n", secs(), peakBytes / 1e9);
    return 0;
  }
  REQ(ac >= 9 && !strcmp(av[1], "run"), "usage: see the head of prove.cpp");
  Up4Map M(av[2]);
  auto A = readAuthorClasses(av[3], M);
  vector<u64> sets(KL.size(), 0);
  {
    FILE* f = fopen(av[4], "r");
    REQ(f, "cannot read %s", av[4]);
    size_t k;
    u64 n;
    int got = 0;
    while (fscanf(f, "%zu %*s %*s %*d %*d %llu", &k, &n) == 2) sets.at(k) = n, got++;
    fclose(f);
    REQ(got == (int)KL.size(), "reach file");
  }
  const string which = av[5];
  vector<char> st(KL.size(), 'r');
  vector<int> theirs(KL.size(), -1);
  for (auto& a : A) st[klassOf[a.q]] = a.st, theirs[klassOf[a.q]] = a.k;
  vector<int> todo;
  for (size_t k = 0; k < KL.size(); k++)
    if (st[k] == which[0]) todo.push_back(k);
  std::sort(todo.begin(), todo.end(), [&](int a, int b) { return sets[a] != sets[b] ? sets[a] > sets[b] : a < b; });
  const int part = atoi(av[6]), parts = atoi(av[7]);
  const u64 limit = ac > 9 ? (u64)atof(av[9]) : 0;
  std::set<int> done;
  if (FILE* f = fopen(av[8], "r")) {
    char line[600];
    int k, h, r;
    while (fgets(line, sizeof line, f))
      if (strchr(line, '\n') && sscanf(line, "%d %d %d", &k, &h, &r) == 3) done.insert(k);
    fclose(f);
  }
  vector<int> mine;
  for (size_t i = 0; i < todo.size(); i++)
    if ((int)(i % parts) == part && !done.count(todo[i])) mine.push_back(todo[i]);
  printf("%s: %zu classes, part %d of %d: %zu to do, %zu done before\n", which.c_str(), todo.size(), part, parts, mine.size(), done.size());
  if (mine.empty()) return 0;
  Ball B;
  getBall(B, 5);
  Reach R3(B, 3);
  const Bits all = allTwelveSets();
  printf("ball and words ready (%.0f s, %.2f GB)\n", secs(), footprintBytes() / 1e9);
  FILE* o = fopen(av[8], "a");
  REQ(o, "cannot write %s", av[8]);
  std::mutex mu;
  vector<Bits> U(nThreads(), Bits(BITW));
  vector<FastSearch> S(nThreads());
  long cnt[3] = {0, 0, 0};
  u64 nodes = 0, sign = 0;
  double next = 60, work = 0;
  parFor(mine.size(), 1, [&](size_t i, int t) {
    const int k = mine[i];
    const double t0 = secs();
    const u32 q = KL[k].rep;
    R3(q, U[t]);
    const u64 n = count(U[t]);
    REQ(n == sets[k], "class %d: %llu sets, reach.cpp found %llu", k, n, sets[k]);
    for (size_t w = 0; w < BITW; w++) {
      REQ(!(U[t][w] & ~all[w]), "a reach set holds something that is not a 12-set");
      U[t][w] ^= all[w];
    }
    PairSearch& Sb = S[t].base;
    Sb.onBad = nullptr;
    const int r = S[t].search(U[t], all, q & 1, limit);
    const double dt = secs() - t0;
    std::lock_guard<std::mutex> g(mu);
    cnt[r]++, nodes += Sb.nodes, sign += Sb.wrongSign, work += dt;
    fprintf(o, "%d %d %d %llu %.2f %llu", k, theirs[k], r, Sb.nodes, dt, n);
    if (r == 1)
      for (int e = 0; e < 12; e++) fprintf(o, " %d-%d", Sb.M.x[e], Sb.M.y[e]);
    fprintf(o, "\n");
    fflush(o);
    if (secs() > next) next = secs() + 60, printf("  %ld classes: %ld without a bad pairing, %ld bad, %ld open  (%.0f s)\n", cnt[0] + cnt[1] + cnt[2], cnt[0], cnt[1], cnt[2], secs());
  });
  fclose(o);
  printf("PROVE %s part %d/%d: %ld classes without a bad pairing, %ld with one, %ld at the node limit; %.3e nodes, %llu complete pairings with the wrong sign; %.0f thread-seconds, %.0f s, peak %.2f GB\n",
         which.c_str(), part, parts, cnt[0], cnt[1], cnt[2], (double)nodes, sign, work, secs(), peakBytes / 1e9);
}
