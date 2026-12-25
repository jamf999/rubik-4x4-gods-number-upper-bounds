// s1p.cpp -- the parity-aware stage 1' distance table (OBTM), rebuilt with the reviewer's own geometry, index and search.
//
// STATE  (a, a1, b, p): a = centre spots of the special pair (8 of 24), a1 = spots of one of its colours (4 of a), b = spots of a second
//        pair (8 of the other 16), p = parity of the wing permutation.  735,471 x 70 x 12,870 x 2 = 1,325,171,647,800 states.
// TARGET a on an axis with a1 in that axis's P12, b on another axis, p = 0  (72 states).
// MOVES  the 36 unit moves (geomcheck: every other block turn is one or two of them, by its OBTM cost, and a rotation; the target is
//        rotation invariant and rotations permute the unit moves, so distances in unit moves are OBTM distances up to rotation).
//
// INDEX (different from ../paper_combo/stage1p_table.cpp, whose rows are the sets a alone):
//   row    = class of (a, a1) under the 96 maps {48 symmetries} x {exchange a1 with a \ a1}
//   column = b up to exchanging the second and third pair (6,435), and p.
// No canonical slot is needed: a slot (row, column, p) stands for |orbit of (a, a1)| x 2 raw states, all at the same distance, because
// each of the 96 x 2 maps keeps the target and permutes the unit moves.  Rows with a stabiliser hold each class several times; that only
// repeats equal values (checked), and classes are counted separately as stabiliser orbits.
// VALUE  2 bits: 3 = not reached, else distance mod 3 (neighbours differ by at most 1, so this determines all distances from the target).
// PASSES while the layer is small: push from layer d.  Then pull: an unreached slot next to layer d gets d + 1.
//
//   s1p rows                      (light) rows, stabilisers, neighbour table, T1 over the rows; writes rows.bin
//   s1p build                     (1.9 GB) the table; writes s1p.tab, layers.txt, deepest.txt (all classes at the largest distance)
//   s1p walk N SEED               random raw states: descend with the table on raw states, count steps, end at a raw target
// Files in RV_DATA.
#include "s1p.h"

static void buildTable() {
  Rows R;
  R.load();
  const size_t NR = R.n;
  REQUIRE(memNow() + NR * ROWW * 8 < 2100000000ull, "table would pass the planned memory");
  std::vector<u64> TAB(NR * ROWW, ~0ull);
  auto at = [&](size_t row, int p) { return &TAB[row * ROWW + p * COLW]; };
  auto setSlot = [&](size_t row, int p, u32 c, int v) {
    u64* w = at(row, p) + c / 32;
    int sh = c % 32 * 2;
    if ((__atomic_load_n(w, __ATOMIC_RELAXED) >> sh & 3) == 3) __atomic_fetch_and(w, ~((u64)(3 ^ v) << sh), __ATOMIC_RELAXED);
  };
  // layer 0
  std::set<std::pair<u32, u32>> tr;
  for (int x = 0; x < 3; x++) for (u32 q : P12[x]) for (int y = 0; y < 3; y++) if (y != x) {
    u32 row, c;
    R.slotOf(AX[x], q, AX[y], row, c);
    // all images under the stabiliser of the row must be set as well
    R.forStab(row, c, [&](u32 c2) { setSlot(row, 0, c2, 0); tr.insert({row, c2}); });
  }
  printf("target: 72 raw states in %zu slots of %zu rows; table %.2f GB  (%.0f s)\n", tr.size(), NR, NR * ROWW * 8 / 1e9, secs());
  std::vector<u64> rawL, clsL, slotL;
  const u64 NSLOT = (u64)NR * NCOLS * 2;
  auto countValue = [&](u64& raw, u64& cls, u64& slots) {  // reached so far
    std::vector<u64> r(nThreads(), 0), k(nThreads(), 0), s(nThreads(), 0);
    parFor(NR, 256, [&](size_t row, int t) {
      u64 un = 0;
      const u64* w = at(row, 0);
      for (int i = 0; i < ROWW; i++) un += __builtin_popcountll(w[i] & w[i] >> 1 & M55);
      un -= ROWW * 32 - 2 * NCOLS;  // padding stays 3
      u64 n = 2 * NCOLS - un;
      s[t] += n;
      r[t] += n * R.orbit[row] * 2;
      if (R.orbit[row] == 96) k[t] += n;
      else for (int p = 0; p < 2; p++) for (u32 c = 0; c < NCOLS; c++) if (R.get(at(row, p), c) != 3) {
        bool least = true;
        R.forStab(row, c, [&](u32 c2) { least &= c2 >= c; REQUIRE(R.get(at(row, p), c2) == R.get(at(row, p), c), "slots of one class differ"); });
        k[t] += least;
      }
    });
    raw = cls = slots = 0;
    for (int t = 0; t < nThreads(); t++) raw += r[t], cls += k[t], slots += s[t];
  };
  u64 pr = 0, pc = 0, ps = 0;
  int D = -1;
  for (int d = 0;; d++) {
    u64 raw, cls, slots;
    countValue(raw, cls, slots);
    if (raw == pr) break;
    D = d;
    rawL.push_back(raw - pr), clsL.push_back(cls - pc), slotL.push_back(slots - ps);
    printf("d = %2d: raw %16llu  classes %12llu  | reached %.6f%%  (%.0f s, %.2f GB)\n", d, (unsigned long long)(raw - pr), (unsigned long long)(cls - pc), 100.0 * raw / 1325171647800.0, secs(), memNow() / 1e9);
    pr = raw, pc = cls, ps = slots;
    const int f = d % 3, v = (d + 1) % 3;
    const u64 left = NSLOT - slots, layer = slotL.back();
    if (left == 0) break;
    if (left > layer * 2 || layer < 100000) {  // push
      parFor(NR, 16, [&](size_t row, int) {
        static thread_local std::vector<u16> L[2];
        for (int p = 0; p < 2; p++) R.listValue(at(row, p), f, L[p]);
        if (L[0].empty() && L[1].empty()) return;
        ColMap M;
        for (int u = 0; u < 36; u++) {
          u32 r2 = R.colMap(row, u, M);
          // a target row with a stabiliser: every image of the slot belongs to the same class and must be set too
          if (R.orbit[r2] == 96) for (int p = 0; p < 2; p++) for (u16 c : L[p]) setSlot(r2, p ^ UODD[u], M(R.colMask[c], R), v);
          else for (int p = 0; p < 2; p++) for (u16 c : L[p]) R.forStab(r2, M(R.colMask[c], R), [&](u32 c2) { setSlot(r2, p ^ UODD[u], c2, v); });
        }
      });
    } else {  // pull
      parFor(NR, 16, [&](size_t row, int) {
        static thread_local std::vector<u16> L[2];
        for (int p = 0; p < 2; p++) R.listValue(at(row, p), 3, L[p]);
        ColMap M;
        u64 F[COLW];
        for (int u = 0; u < 36 && !(L[0].empty() && L[1].empty()); u++) {
          u32 r2 = R.colMap(row, u, M);
          for (int p = 0; p < 2; p++) {
            if (L[p].empty()) continue;
            const u64* w = at(r2, p ^ UODD[u]);
            for (int i = 0; i < COLW; i++) { u64 x = __atomic_load_n(w + i, __ATOMIC_RELAXED) ^ CODE[f]; F[i] = ~(x | x >> 1) & M55; }
            size_t k = 0;
            for (u16 c : L[p]) { u32 c2 = M(R.colMask[c], R); if (F[c2 / 32] >> (c2 % 32 * 2) & 1) setSlot(row, p, c, v); else L[p][k++] = c; }
            L[p].resize(k);
          }
        }
      });
    }
  }
  REQUIRE(pr == 1325171647800ull && ps == NSLOT, "not all states reached: %llu", (unsigned long long)pr);
  printf("ALL %llu raw states reached, %llu classes, largest distance %d  (%.0f s, peak %.2f GB)\n", (unsigned long long)pr, (unsigned long long)pc, D, secs(), memPeak / 1e9);
  FILE* g = fopen((dataDir() + "/layers.txt").c_str(), "w");
  REQUIRE(g, "layers.txt");
  for (int d = 0; d <= D; d++) fprintf(g, "%d %llu %llu\n", d, (unsigned long long)rawL[d], (unsigned long long)clsL[d]);
  fclose(g);
  {  // the deepest layer: D is known to be the only unreached layer of value D % 3 whose neighbours all lie at D-1 or D
    std::mutex mu;
    std::vector<std::array<u32, 5>> deep;
    // slots of value D%3 without a neighbour of value (D+1)%3 and with a neighbour of value (D-1)%3 are not enough to separate D from D-3,
    // so the walk length is used.  Candidates first: value D%3 and no neighbour of value (D+1)%3 (a local maximum).
    parFor(NR, 16, [&](size_t row, int) {
      static thread_local std::vector<u16> L[2];
      for (int p = 0; p < 2; p++) R.listValue(at(row, p), D % 3, L[p]);
      ColMap M;
      for (int u = 0; u < 36 && !(L[0].empty() && L[1].empty()); u++) {
        u32 r2 = R.colMap(row, u, M);
        for (int p = 0; p < 2; p++) {
          const u64* w = at(r2, p ^ UODD[u]);
          size_t k = 0;
          for (u16 c : L[p]) if (R.get(w, M(R.colMask[c], R)) != (D + 1) % 3) L[p][k++] = c;
          L[p].resize(k);
        }
      }
      for (int p = 0; p < 2; p++) for (u16 c : L[p]) {
        u32 a = R.a[row], a1 = R.a1[row], b = scatter(R.colMask[c], FULL24 ^ a);
        if (R.walk(TAB.data(), a, a1, b, p, nullptr, 0) != D) continue;
        bool least = true;
        int st = 0;
        R.forStab(row, c, [&](u32 c2) { least &= c2 >= c; st += c2 == c; });
        if (least) { std::lock_guard<std::mutex> l(mu); deep.push_back({a, a1, b, (u32)p, (u32)(192 / st)}); }
      }
    });
    std::sort(deep.begin(), deep.end());
    u64 rw = 0;
    FILE* h = fopen((dataDir() + "/deepest.txt").c_str(), "w");
    REQUIRE(h, "deepest.txt");
    for (auto& x : deep) { fprintf(h, "%06x %06x %06x %u %u\n", x[0], x[1], x[2], x[3], x[4]); rw += x[4]; }
    fclose(h);
    printf("deepest layer d = %d: %zu classes, raw %llu, listed in deepest.txt  (%.0f s)\n", D, deep.size(), (unsigned long long)rw, secs());
    REQUIRE(deep.size() == clsL[D] && rw == rawL[D], "deepest layer list");
  }
  FILE* h = fopen((dataDir() + "/s1p.tab.new").c_str(), "wb");
  REQUIRE(h && fwrite(TAB.data(), 8, TAB.size(), h) == TAB.size() && !fclose(h), "cannot write the table");
  rename((dataDir() + "/s1p.tab.new").c_str(), (dataDir() + "/s1p.tab").c_str());
  printf("BUILD PASSED; wrote s1p.tab  (%.0f s, peak %.2f GB)\n", secs(), memPeak / 1e9);
}

static void walkTest(long N, u64 seed) {
  Rows R;
  R.load();
  TableFile T(R.n);
  std::vector<std::array<long, 32>> H(nThreads());
  for (auto& h : H) h.fill(0);
  parFor(N, 256, [&](size_t i, int t) {
    std::mt19937_64 rng(seed * 1000003 + i);
    std::array<int, 24> q;
    std::iota(q.begin(), q.end(), 0);
    for (int k = 23; k > 0; k--) std::swap(q[k], q[rng() % (k + 1)]);
    u32 a1 = 0, a2 = 0, b = 0;
    for (int k = 0; k < 4; k++) a1 |= 1u << q[k], a2 |= 1u << q[4 + k];
    for (int k = 8; k < 16; k++) b |= 1u << q[k];
    H[t][R.walk(T.t, a1 | a2, a1, b, rng() & 1, nullptr, rng() | 1)]++;
  });
  FILE* g = fopen((dataDir() + "/layers.txt").c_str(), "r");
  REQUIRE(g, "layers.txt");
  std::vector<double> share;
  int d;
  unsigned long long raw, cls;
  while (fscanf(g, "%d %llu %llu", &d, &raw, &cls) == 3) share.push_back(raw / 1325171647800.0);
  fclose(g);
  double chi = 0;
  for (size_t k = 0; k < share.size(); k++) {
    long n = 0;
    for (auto& h : H) n += h[k];
    double e = share[k] * N;
    if (e > 5) chi += (n - e) * (n - e) / e;
    if (n || e > 0.5) printf("  walk length %2zu: %9ld states, expected from the layer sizes %.1f\n", k, n, e);
  }
  for (size_t k = share.size(); k < 32; k++) for (auto& h : H) REQUIRE(h[k] == 0, "walk longer than the largest distance");
  printf("WALK PASSED: %ld random raw states walked to a raw target with the table (chi^2 %.1f over the common lengths)  (%.0f s)\n", N, chi, secs());
}

int main(int ac, char** av) {
  REQUIRE(ac >= 2, "usage: s1p rows | build | walk N SEED");
  setvbuf(stdout, 0, _IOLBF, 0);
  std::string m = av[1];
  memCap(m == "build" ? 2.0 : 1.0);
  geomInit();
  if (m == "rows") { Rows R; R.make(); }
  else if (m == "build") buildTable();
  else if (m == "walk" && ac >= 4) walkTest(atol(av[2]), atoll(av[3]));
  else fail("unknown mode");
}
