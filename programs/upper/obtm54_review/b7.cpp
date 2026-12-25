// b7.cpp -- B_7 = empty (OBTM, even parity) by the reviewer's own family computation (fam.h) and complete enumeration (match.h).
//   b7 test            self tests of the enumerator (small cases against brute force, planted matchings, the parity rule)
//   b7 sizes           family sizes of all 48 columns for depths 0..7, and the intersections
//   b7 search K E      search the depth-K families, E = even | odd | common; even and common must be complete with 0 bad matchings
#include "fam.h"
#include "match.h"
static const size_t NW = 2704156;
static void selfTest() {
  MatchTables T(11);
  std::mt19937_64 rng(12345);
  int K = kappa();
  // parity rule on random matchings and labellings, and on real wing permutations
  for (int it = 0; it < 20000; it++) {
    std::vector<int> left(24);
    std::iota(left.begin(), left.end(), 0);
    std::vector<std::pair<int, int>> M;
    int sr = 0, f = 0;
    u32 S = 0;
    while (!left.empty()) {
      int r = rng() % (left.size() - 1), x = left[0], y = left[r + 1];
      sr += r;
      if (rng() & 1) S |= 1u << y, f++; else S |= 1u << x;
      M.push_back({x, y});
      left.erase(left.begin() + r + 1), left.erase(left.begin());
    }
    REQUIRE(labelParity(M, S) == ((K + sr + f) & 1), "parity rule");
  }
  for (int it = 0; it < 2000; it++) {  // a real wing arrangement: the home labelling is legal; k relabelled pairs change the parity by k
    std::vector<int> at(24);
    std::iota(at.begin(), at.end(), 0);
    std::shuffle(at.begin(), at.end(), rng);  // wing i is at place at[i]
    u8 p[24];
    for (int i = 0; i < 24; i++) p[i] = at[i];
    std::vector<std::pair<int, int>> M;
    u32 S = 0;
    int k = 0;
    for (int l = 0; l < 24; l++) if (LOWW >> l & 1) { int x = at[l], y = at[PARTN[l]]; M.push_back({x, y}); if (rng() & 1) S |= 1u << y, k++; else S |= 1u << x; }
    REQUIRE(labelParity(M, S) == (oddPerm(p, 24) ^ (k & 1)), "legal = even number of relabelled pairs");
  }
  printf("parity rule: 20,000 random (matching, labelling) pairs and 2,000 real wing arrangements agree with the definition (KAPPA = %d)\n", K);
  // small cases: n pairs on 2n places, brute force over all matchings with the same rule
  long cases = 0, withBad = 0;
  for (int n = 3; n <= 6; n++) for (int it = 0; it < (n == 6 ? 60 : 400); it++) {
    size_t N = T.sets[n].size();
    double q = 0.5 + 0.5 * (rng() % 1000) / 1000.0;
    std::vector<u8> R(N);
    for (auto& v : R) v = (rng() >> 11) * 0x1p-53 < q;
    std::vector<u32> rk(1u << (2 * n), 0);
    for (u32 i = 0; i < N; i++) rk[T.sets[n][i]] = i;
    for (int want = 0; want < 2; want++) {
      u64 brute = 0;
      std::vector<std::pair<int, int>> M;
      std::function<void(u32, int)> rec = [&](u32 left, int sr) {
        if (!left) {
          for (u32 k = 0; k < 1u << n; k++) if (((sr + __builtin_popcount(k)) & 1) == want) {
            u32 S = 0;
            for (int i = 0; i < n; i++) S |= 1u << (k >> i & 1 ? M[i].second : M[i].first);
            if (!R[rk[S]]) return;
          }
          brute++;
          return;
        }
        int x = __builtin_ctz(left), r = 0;
        for (u32 v = left & (left - 1); v; v &= v - 1, r++) { int y = __builtin_ctz(v); M.push_back({x, y}); rec(left & ~(1u << x) & ~(1u << y), sr + r); M.pop_back(); }
      };
      rec((1u << (2 * n)) - 1, 0);
      MatchSearch S(T, n, want, ~0ull), S0(T, n, want, ~0ull);
      S.run(R);
      S0.dense = true;
      S0.run(R);
      for (int l = 0; l <= n; l++) REQUIRE(S.nodes[l] == S0.nodes[l], "list version visits other nodes");
      REQUIRE(S.found == brute && S0.found == brute, "n = %d: enumerator %llu, brute force %llu", n, (unsigned long long)S.found, (unsigned long long)brute);
      cases++, withBad += brute > 0;
    }
  }
  printf("small cases: %ld (n = 3..6 pairs), %ld with bad matchings: exact counts agree with brute force\n", cases, withBad);
  {  // full counts when nothing is excluded: (2n-1)!! matchings
    for (int n = 2; n <= 7; n++) { std::vector<u8> R(T.sets[n].size(), 1); MatchSearch S(T, n, n & 1, ~0ull); S.run(R); u64 w = 1; for (int k = 2 * n - 1; k > 1; k -= 2) w *= k; REQUIRE(S.found == w, "full count n = %d", n); }
    printf("with no restriction the enumerator visits all (2n-1)!! matchings, n = 2..7\n");
  }
}
int main(int ac, char** av) {
  REQUIRE(ac >= 2, "usage: b7 test | sizes | search K even|odd|common");
  setvbuf(stdout, 0, _IOLBF, 0);
  memCap(1.9);
  geomInit();
  std::string mode = av[1];
  if (mode == "test") selfTest();
  SubsetIndex<12> R;
  REQUIRE(R.set.size() == NW, "wing sets");
  if (mode == "test") {  // planted matchings at full size: found when all 2,048 legal labellings are in R, gone when one is taken out
    MatchTables T(12);
    for (size_t i = 0; i < NW; i += 9973) REQUIRE(T.sets[12][i] == R.set[i], "index order");
    std::mt19937_64 rng(99);
    int K = kappa();
    for (int it = 0; it < 12; it++) {
      double q = it % 3 == 0 ? 0.3 : it % 3 == 1 ? 0.6 : 0.75;
      int p = it & 1;
      std::vector<u8> A(NW);
      for (auto& v : A) v = (rng() >> 11) * 0x1p-53 < q;
      std::vector<int> pl(24);
      std::iota(pl.begin(), pl.end(), 0);
      std::shuffle(pl.begin(), pl.end(), rng);
      std::vector<std::pair<int, int>> M;
      for (int i = 0; i < 12; i++) M.push_back({pl[2 * i], pl[2 * i + 1]});
      std::vector<u32> legal;
      for (u32 k = 0; k < 4096; k++) { u32 S = 0; for (int i = 0; i < 12; i++) S |= 1u << (k >> i & 1 ? M[i].second : M[i].first); if (labelParity(M, S) == p) legal.push_back(R(S)); }
      REQUIRE(legal.size() == 2048 && std::set<u32>(legal.begin(), legal.end()).size() == 2048, "2,048 different legal labellings");
      for (u32 s : legal) A[s] = 1;
      MatchSearch S(T, 12, (p + K) & 1, ~0ull);
      S.run(A);
      A[legal[rng() % 2048]] = 0;
      MatchSearch S2(T, 12, (p + K) & 1, ~0ull);
      S2.run(A);
      REQUIRE(S.found == 1 && S2.found == 0, "planted matching: found %llu, then %llu", (unsigned long long)S.found, (unsigned long long)S2.found);
    }
    printf("full size: 12 planted matchings found, each gone after removing one of its 2,048 labellings  (%.0f s, %.2f GB)\nB7 SELF TEST PASSED\n", secs(), memPeak / 1e9);
    return 0;
  }
  Family B;
  B.build(3);
  printf("states within 3 unit moves of the entry set:");
  for (u64 l : B.layer) printf(" %llu", (unsigned long long)l);
  printf("; %zu centre arrangements  (%.0f s)\n", B.grp.size(), secs());
  std::vector<std::vector<u8>> D;
  const char* cache = getenv("RV_DCACHE");  // file with the 48 x 2,704,156 distances written by an earlier run of this program
  if (FILE* f = cache ? fopen(cache, "rb") : nullptr) {
    D.assign(NCOL, std::vector<u8>(NW));
    for (auto& d : D) REQUIRE(fread(d.data(), 1, NW, f) == NW, "cache");
    fclose(f);
  } else {
    D = familyDistances(B, R, 4);
    if (cache) { FILE* g = fopen((std::string(cache) + ".new").c_str(), "wb"); REQUIRE(g, "cache"); for (auto& d : D) REQUIRE(fwrite(d.data(), 1, NW, g) == NW, "cache"); fclose(g); rename((std::string(cache) + ".new").c_str(), cache); }
  }
  printf("distances of all 48 columns, exact up to 7  (%.0f s, %.2f GB)\n", secs(), memNow() / 1e9);
  auto size = [&](int c, int k) { u64 n = 0; for (u8 d : D[c]) n += d <= k; return n; };
  if (mode == "sizes") {
    for (int c = 0; c < NCOL; c++) {
      printf("column %2d (pattern %06x, b on %c, parity %d):", c, P12[2][c / 4], c >> 1 & 1 ? 'x' : 'y', c & 1);
      for (int k = 0; k <= 7; k++) printf(" %llu", (unsigned long long)size(c, k));
      printf("\n");
    }
    for (int p = 0; p < 2; p++) for (int k = 5; k <= 7; k++) {
      u64 in = 0, un = 0;
      for (size_t w = 0; w < NW; w++) { bool all = true, any = false; for (int c = p; c < NCOL; c += 2) { bool y = D[c][w] <= k; all &= y; any |= y; } in += all; un += any; }
      printf("parity %d, depth %d: in all 24 columns %llu wing sets = %llu cuts; in some column %llu\n", p, k, (unsigned long long)in, (unsigned long long)in / 2, (unsigned long long)un);
    }
    // closed under complement (relabelling all 12 pairs)
    for (int c = 0; c < NCOL; c++) for (size_t w = 0; w < NW; w++) REQUIRE(D[c][w] == D[c][R(FULL24 ^ R.set[w])], "complement");
    printf("every family is closed under complement  (%.0f s)\n", secs());
    return 0;
  }
  REQUIRE(mode == "search" && ac >= 4, "usage");
  int k = atoi(av[2]);
  std::string what = av[3];
  for (auto& d : D) d.shrink_to_fit();
  MatchTables T(12);
  int K = kappa();
  auto search = [&](const std::vector<u8>& bad, int p, u64 lim, const std::string& name) {
    double t0 = secs();
    MatchSearch S(T, 12, (p + K) & 1, lim);
    S.run(bad);
    printf("%s: %llu bad matchings%s; nodes by pairs placed:", name.c_str(), (unsigned long long)S.found, S.found >= lim ? " (stopped)" : " (complete)");
    for (int n = 11; n >= 0; n--) printf(" %llu", (unsigned long long)S.nodes[n]);
    printf("  (%.0f s)\n", secs() - t0);
    for (size_t i = 0; i < S.example.size() && i < 1; i++) {
      int legal, in = legalInside(S.example[i], p, [&](u32 s) { return bad[R(s)]; }, &legal);
      printf("   e.g.");
      for (auto& q : S.example[i]) printf(" %d-%d", q.first, q.second);
      printf("   direct recount: %d legal labellings, %d of them not reached\n", legal, in);
      REQUIRE(legal == 2048 && in == 2048, "reported matching is not bad");
    }
    return (u64)S.found;
  };
  u64 total = 0;
  if (what == "common") {
    std::vector<u8> bad(NW, 0);
    for (int c = 0; c < NCOL; c += 2) for (size_t w = 0; w < NW; w++) bad[w] |= D[c][w] > k;
    total = search(bad, 0, 1, "common family of the 24 even columns, depth " + std::to_string(k));
  } else {
    int p = what == "odd";
    // columns with equal sets D <= k are searched once
    std::vector<int> distinct;
    std::vector<std::vector<int>> same;
    for (int z = 0; z < 24; z++) {
      int c = z * 2 + p, hit = -1;
      for (size_t i = 0; i < distinct.size() && hit < 0; i++) { bool eq = true; for (size_t w = 0; w < NW && eq; w++) eq = (D[c][w] <= k) == (D[distinct[i]][w] <= k); if (eq) hit = i; }
      if (hit < 0) distinct.push_back(c), same.push_back({c}); else same[hit].push_back(c);
    }
    printf("%zu different sets among the 24 columns:", distinct.size());
    for (auto& v : same) { printf(" {"); for (int c : v) printf(" %d", c); printf(" }"); }
    printf("\n");
    int from = ac > 4 ? atoi(av[4]) : 0, to = ac > 5 ? atoi(av[5]) : (int)distinct.size();
    for (int z = from; z < std::min<int>(to, distinct.size()); z++) {
      int c = distinct[z];
      std::vector<u8> bad(NW);
      for (size_t w = 0; w < NW; w++) bad[w] = D[c][w] > k;
      char nm[100];
      snprintf(nm, sizeof nm, "column %d (pattern %06x, b on %c, parity %d), depth %d", c, P12[2][c / 4], c >> 1 & 1 ? 'x' : 'y', p, k);
      total += search(bad, p, 1, nm) > 0;
    }
  }
  printf("RESULT %s depth %d: %llu with a bad matching  (%.0f s, peak %.2f GB)\n", what.c_str(), k, (unsigned long long)total, secs(), memPeak / 1e9);
}
