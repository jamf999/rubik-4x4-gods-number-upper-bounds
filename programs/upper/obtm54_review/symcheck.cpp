// symcheck.cpp -- the facts behind "one certificate per class": which maps keep the stage 1' target, the stage 3 entry set, the legal
// labellings and the distance families.  Light (0.2 GB, seconds).  Needs famD.bin in RV_DATA (written by b7).
//
// A class = states (a, a1, b, p) up to 48 symmetries g, exchange of a1 with a \ a1 (colours of the special pair) and exchange of b with the
// third pair.  A certificate for one member serves all, if for each of these maps
//   (1) unit moves go to unit moves, the target and the entry set go to themselves;
//   (2) legal labellings go to legal labellings:  parity(gM, gS) = parity(M, S) + parity of g on the wings, so g must be even on the wings.
#include "fam.h"
#include "match.h"
#include "s1p.h"
int main() {
  setvbuf(stdout, 0, _IOLBF, 0);
  memCap(1.0);
  geomInit();
  int odd = 0, mirrors = 0;
  for (auto& s : SYMS) odd += s.a.wodd, mirrors += s.det < 0;
  REQUIRE(odd == 0 && mirrors == 24, "a symmetry is odd on the wings");
  for (auto& s : SYMS) for (int u : UNIT) {  // s^-1 u s is a unit move
    bool ok = false;
    for (int v : UNIT) ok |= sameAction(compose(MV[u].a, s.a), compose(s.a, MV[v].a));
    REQUIRE(ok, "unit moves are not permuted");
  }
  printf("all 48 symmetries (24 of them mirrors) are even on the 24 wing places and permute the 36 unit moves\n");
  typedef std::array<u32, 4> T4;
  std::set<T4> target;
  for (int x = 0; x < 3; x++) for (int y = 0; y < 3; y++) if (x != y) for (u32 q : P12[x]) target.insert({AX[x], q, AX[y], 0});
  REQUIRE(target.size() == 72, "target");
  for (int g = 0; g < 48; g++) for (int e = 0; e < 4; e++) for (auto& t : target) {
    u32 a = SXI[g](t[0]), a1 = SXI[g](t[1]), b = SXI[g](t[2]);
    if (e & 1) a1 ^= a;
    if (e & 2) b = FULL24 ^ a ^ b;
    REQUIRE(target.count({a, a1, b, 0}), "target is not closed");
  }
  auto E = Family::entrySet();
  std::set<std::pair<u64, u32>> S;
  for (auto& s : E) S.insert({s.k, s.w});
  REQUIRE(S.size() == 144, "entry set");
  for (int g = 0; g < 48; g++) for (int e = 0; e < 8; e++) for (auto& s : E) {
    Centre c;
    int p;
    unCentreKey(s.k, c, p);
    u32 a = SXI[g](c.a), a1 = SXI[g](c.a1), b = SXI[g](c.b), w = SWI[g](s.w);
    if (e & 1) a1 ^= a;
    if (e & 2) b = FULL24 ^ a ^ b;
    if (e & 4) w ^= FULL24;
    REQUIRE(p == 0 && S.count({centreKey(a, a1, b, 0), w}), "entry set is not closed");
  }
  printf("target (72 states) and entry set (144 states) are closed under the 48 symmetries, both colour exchanges and relabelling all 12 pairs\n");
  // entry states satisfy the conditions of a merged stage 3 start in the standard frame, one rotation each
  for (auto& s : E) {
    Centre c;
    int p, n = 0;
    unCentreKey(s.k, c, p);
    for (int q : ROTS) if (SXI[q](c.a) == AX[2] && SXI[q](c.b) == AX[1]) { u32 w = SWI[q](s.w); REQUIRE(inP12(2, SXI[q](c.a1)) && (w == LOWW || w == (FULL24 ^ LOWW)), "entry state"); n++; }
    REQUIRE(n == 4, "4 rotations per entry state");
  }
  printf("every entry state is turned by exactly 4 rotations to: special pair on z with pattern in P12, second pair on y, labelled wings = LOW or HIGH\n");
  // legality under moves and symmetries, on random matchings
  std::mt19937_64 rng(4);
  for (int it = 0; it < 20000; it++) {
    std::vector<int> pl(24);
    std::iota(pl.begin(), pl.end(), 0);
    std::shuffle(pl.begin(), pl.end(), rng);
    std::vector<std::pair<int, int>> M, N;
    u32 s = 0;
    for (int i = 0; i < 12; i++) M.push_back({pl[2 * i], pl[2 * i + 1]}), s |= 1u << pl[2 * i + (rng() & 1)];
    bool sym = it & 1;
    const Action& A = sym ? SYMS[rng() % 48].a : MV[UNIT[rng() % 36]].a;
    for (auto& q : M) N.push_back({A.w[q.first], A.w[q.second]});
    REQUIRE(labelParity(N, Img(A.w)(s)) == (labelParity(M, s) ^ A.wodd), "legality");
  }
  printf("legal labellings stay legal: 20,000 random (matching, labelling) pairs moved by unit moves and symmetries\n");
  // the families: D[column] is invariant under the 48 symmetries that keep the z axis, and the exchanges
  SubsetIndex<12> R;
  FILE* f = fopen((dataDir() + "/famD.bin").c_str(), "rb");
  REQUIRE(f, "famD.bin");
  std::vector<std::vector<u8>> D(NCOL, std::vector<u8>(R.set.size()));
  for (auto& d : D) REQUIRE(fread(d.data(), 1, d.size(), f) == d.size(), "famD.bin");
  fclose(f);
  std::atomic<long> n(0);
  parFor(NCOL, 1, [&](size_t col, int) {
    Centre c = columnCentre(col);
    for (int g = 0; g < 48; g++) if (SXI[g](c.a) == AX[2]) for (int e = 0; e < 4; e++) {
      u32 a1 = SXI[g](c.a1), b = SXI[g](c.b);
      if (e & 1) a1 ^= AX[2];
      if (e & 2) b = FULL24 ^ AX[2] ^ b;
      int to = columnOf(AX[2], a1, b, col & 1);
      REQUIRE(to >= 0, "column");
      for (size_t w = (col * 7 + g) % 16; w < R.set.size(); w += 16) REQUIRE(D[col][w] == D[to][R(SWI[g](R.set[w]))], "families are not invariant");
      n++;
    }
  });
  printf("distance families: invariant under all these maps (%ld column maps, every 16th wing set)\nSYMCHECK PASSED  (%.0f s, peak %.2f GB)\n", n.load(), secs(), memPeak / 1e9);
}
