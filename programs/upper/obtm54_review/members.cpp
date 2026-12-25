// members.cpp -- the families F_K used by b7 and cert, checked on random samples with explicit words on raw states.
//
//   members N SEED      needs famD.bin in RV_DATA; about 0.3 GB
// For N random (even column, wing set) with table distance d <= 7 (drawn evenly over d = 4..7): an explicit word of d unit moves is found and
// applied to the raw state, and the end is compared with the conditions of a stage 3 start, not with the ball; no shorter word may exist.
// For N random sets outside F_7: no word of at most 7 unit moves exists.  Words are enumerated here without any reduction (36^4 prefixes).
#include "fam.h"
struct Raw { u32 a, a1, b, w; int p; };
static Raw step(const Raw& s, int u) { return {UX[u](s.a), UX[u](s.a1), UX[u](s.b), UW[u](s.w), s.p ^ UODD[u]}; }
static bool isStart(const Raw& s) {  // some rotation gives: special pair on z in P12, second pair on y, labelled wings LOW or HIGH; parity even
  if (s.p) return false;
  for (int q : ROTS) if (SXI[q](s.a) == AX[2] && SXI[q](s.b) == AX[1] && inP12(2, SXI[q](s.a1))) { u32 w = SWI[q](s.w); if (w == LOWW || w == (FULL24 ^ LOWW)) return true; }
  return false;
}
int main(int ac, char** av) {
  REQUIRE(ac == 3, "usage: members N SEED");
  setvbuf(stdout, 0, _IOLBF, 0);
  memCap(1.0);
  geomInit();
  long N = atol(av[1]);
  u64 seed = atoll(av[2]);
  Family B;
  B.build(3);
  SubsetIndex<12> R;
  std::vector<std::vector<u8>> D(NCOL, std::vector<u8>(R.set.size()));
  FILE* f = fopen((std::string(getenv("RV_DATA") ? getenv("RV_DATA") : ".") + "/famD.bin").c_str(), "rb");
  REQUIRE(f, "famD.bin");
  for (auto& d : D) REQUIRE(fread(d.data(), 1, d.size(), f) == d.size(), "famD.bin");
  fclose(f);
  std::atomic<long> in(0), out(0);
  std::array<std::atomic<long>, 8> byD{};
  parFor(2 * N, 1, [&](size_t i, int) {
    std::mt19937_64 rng(seed * 7919 + i);
    bool member = (long)i < N;
    int want = member ? 4 + int(i % 4) : 99, col;
    u32 k;
    do col = 2 * (rng() % 24), k = rng() % R.set.size(); while (D[col][k] != want);
    Centre c = columnCentre(col);
    Raw x{c.a, c.a1, c.b, R.set[k], 0};
    int best = 99;
    std::vector<int> st, w;
    std::function<void(const Raw&, int)> rec = [&](const Raw& s, int left) {
      int d = B.depthOf(centreKey(s.a, s.a1, s.b, s.p), s.w);
      if (d < 99 && (int)st.size() + d < best) best = st.size() + d, w = st;
      if (left) for (int u = 0; u < 36; u++) { st.push_back(u); rec(step(s, u), left - 1); st.pop_back(); }
    };
    rec(x, 4);
    REQUIRE(best == want, "column %d, set %06x: table %d, words %d", col, x.w, want, best);
    if (!member) { out++; return; }
    Raw s = x;
    for (int u : w) s = step(s, u);
    while (!isStart(s)) {  // finish the word move by move
      int d = B.depthOf(centreKey(s.a, s.a1, s.b, s.p), s.w);
      bool ok = false;
      for (int u = 0; u < 36 && !ok; u++) { Raw t = step(s, u); if (B.depthOf(centreKey(t.a, t.a1, t.b, t.p), t.w) < d) s = t, w.push_back(u), ok = true; }
      REQUIRE(ok, "descent");
    }
    REQUIRE((int)w.size() == want, "word length");
    in++, byD[want]++;
  });
  printf("MEMBERS PASSED: %ld members (%ld / %ld / %ld / %ld at distance 4 / 5 / 6 / 7) reached a stage 3 start with exactly the tabulated number of moves; %ld non-members have no word of at most 7  (%.0f s, %.2f GB)\n",
         in.load(), byD[4].load(), byD[5].load(), byD[6].load(), byD[7].load(), out.load(), secs(), memPeak / 1e9);
}
