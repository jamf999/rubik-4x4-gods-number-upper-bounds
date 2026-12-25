// scan2.cpp -- the EXACT set of stage-1' classes that no route covers for stages 1+2 <= T, for any list of snapshot routes.
// The paper uses it for SSTM with T = 16 and the two routes p12 (distance <= 9) and zg (distance <= 7) of Lemma 8.3 (Computation 8.5).
// Includes s1p_metric.cpp (main renamed).
//
// Routes for a special pair P with split sp, second pair Q, parity p (class (P, sp, Q, p) of s1p_metric's index):
//   route 0  "ours":  T1(P, sp) <= SC_T1 (the table of ../m12_tables.h), then the 43-move stage 2 (<= 11); off when SC_T1 is not set
//   route 1  the p12 snapshot of SC_ROUTES' first item (d <= L, then 7 by the families);  candidates = canonical classes with this bit 0
//   route r  every further item of SC_ROUTES: the class's bit in <dir>/le<L>.bits
// The class x = (a, a1, b, par) is covered iff  A(a1) or [all 70 splits s of b: B(s)] or [all 70 splits s of c: C(s)].
// The snapshots are read only; no 2-bit table is needed (a slot whose bit is 0 everywhere is tested for being canonical).
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/pilot_bin/scan2" scan2.cpp
//   SC_ROUTES="<goal>:<dir>:<L>[:<good bits>],..." SC_T1=<Tm> M12_MEMCAP=6500000000 M12_THREADS=6 nice -n 10 \
//       "$TMPDIR/pilot_bin/scan2" SSTM|BTM <T> scan <out dir> <out name>
//   ... "$TMPDIR/pilot_bin/scan2" SSTM|BTM <T> check <out dir> <out name> <N> [seed]
//   ... SC_LIST=<list> "$TMPDIR/pilot_bin/scan2" SSTM|BTM <T> splits <out dir> <out.txt> <N> [seed]   (failing splits of b and c; not used in the paper)
// <goal> is p12, c0, zeta or zg (zg needs the good-column bits of colgood.cpp); <dir> is under "$CUBE_DATA/".  The first item must
// be the p12 route; its layers.txt gives the number of candidates (classes beyond L), which the scan must meet exactly.
// Optional: SC_SPLIT=<dir>:<L> splits the tallies by "within L" of that p12 snapshot; SC_LIST=<path> scans only the listed classes (a sorted
// list of candidates, e.g. the output of a scan with fewer routes or a smaller T); SC_MAXLIST (default 100,000,000) caps the stored list.
// Mode check redoes every route decision of N classes (half from the output list, half uniform over the candidates or SC_LIST) by
// bounded IDA* over all 63 moves with metric costs, using no snapshot.
#define main s1p_main
#include "s1p_metric.cpp"
#undef main

struct Bits {
  vector<u64> v;
  void load(const string& p) {
    v.assign(NROWS * (size_t)BPR, 0);
    CHECK(loadVec(p, v.data(), v.size() * 8), "cannot load %s", p.c_str());
  }
  inline bool get(u64 gi) const {
    u64 row = gi / PERROW, s = gi % PERROW;
    return v[row * BPR + (s >> 6)] >> (s & 63) & 1;
  }
};
struct Route {
  string goal, dir, good;
  int L, g;  // g: IDA* goal (0 p12, 1 c0, 2 zeta, 4 + k zg table k)
};
static vector<Route> RT;
static vector<vector<u64>> GT;  // zg tables
static inline bool goodColT(const vector<u64>& G, int x, u32 a1, u32 b, int p) {
  const int q = ROTX[x];
  u32 v = SX[q](a1), u = SX[q](b);
  u32 idx = (pext24(u, ALL ^ FBs) << 8 | pext24(v, FBs)) << 1 | p;
  return G[idx >> 6] >> (idx & 63) & 1;
}
// IDA* (the goals of s1p_metric.cpp, the zg goal with its table as a parameter)
static bool goalOf(int g, const St& s) {
  int x = axisOf(s.a);
  if (x < 0) return false;
  if (g >= 4) return goodColT(GT[g - 4], x, s.a1, s.b, s.par);
  if (g == 2) return !(s.par == 1 && onOtherAxis(x, s.b) && inList(BADX[x], s.a1));
  if (s.par || !onOtherAxis(x, s.b)) return false;
  return inList(g == 1 ? C0X[x] : P12X[x], s.a1);
}
static inline int hG(int g, const St& s) { return g == 2 || g >= 4 ? TA[rankSet(s.a)] : max(h1(s), hPM(s)); }
static bool dfsG(int g, const St& s, int cost, int bound, int lastAx, int lastBlk) {
  if (goalOf(g, s)) return true;
  for (int m : MV) {
    const BM& b = BMV[m];
    int blk = b.i * 4 + b.j;
    if (b.ax == lastAx && blk <= lastBlk) continue;
    int c = moveCost(b, MET);
    if (cost + c > bound) continue;
    St u = applyMove(m, s);
    if (cost + c + hG(g, u) > bound) continue;
    if (dfsG(g, u, cost + c, bound, b.ax, blk)) return true;
  }
  return false;
}
static bool within(int g, const St& s, int bound) {
  if (bound < 0) return false;
  for (int B = hG(g, s); B <= bound; B++)
    if (dfsG(g, s, 0, B, -1, -1)) return true;
  return false;
}
static vector<u64> readList(const string& p) {
  vector<u64> U;
  FILE* f = fopen(p.c_str(), "rb");
  CHECK(f, "cannot open %s", p.c_str());
  fseek(f, 0, SEEK_END);
  U.resize(ftell(f) / 8);
  fseek(f, 0, SEEK_SET);
  CHECK(fread(U.data(), 8, U.size(), f) == U.size(), "read %s", p.c_str());
  fclose(f);
  return U;
}
static vector<string> splitStr(const string& s, char c) {
  vector<string> v;
  size_t pos = 0;
  while (pos <= s.size()) {
    size_t q = s.find(c, pos);
    if (q == string::npos) q = s.size();
    v.push_back(s.substr(pos, q - pos));
    pos = q + 1;
  }
  return v;
}
int main(int ac, char** av) {
  CHECK(ac >= 6, "usage: scan2 SSTM|BTM T scan|check|splits <out dir> <out name> [N seed]");
  if (const char* e = getenv("M12_THREADS")) NT = atoi(e);
  setvbuf(stdout, 0, _IOLBF, 0);
  startWatchdog();
  string metric = av[1];
  CHECK(metric == "SSTM" || metric == "BTM", "metric SSTM or BTM");
  setup(metric, "p12");
  const int T = atoi(av[2]);
  const string mode = av[3];
  const string home = cubeData("");
  const string outPath = home + av[4] + "/" + av[5];
  const int Tm = getenv("SC_T1") ? atoi(getenv("SC_T1")) : -1;
  CHECK(getenv("SC_ROUTES"), "SC_ROUTES needed");
  for (const string& it : splitStr(getenv("SC_ROUTES"), ',')) {
    vector<string> f = splitStr(it, ':');
    CHECK(f.size() >= 3, "route item %s", it.c_str());
    Route r{f[0], f[1], f.size() > 3 ? f[3] : "", atoi(f[2].c_str()), -1};
    r.g = r.goal == "p12" ? 0 : r.goal == "c0" ? 1 : r.goal == "zeta" ? 2 : r.goal == "zg" ? 4 + (int)GT.size() : -1;
    CHECK(r.g >= 0, "goal %s", r.goal.c_str());
    if (r.goal == "zg") {
      CHECK(!r.good.empty(), "zg route %s needs its good-column bits", it.c_str());
      loadGood(r.good);
      GT.push_back(GOODBITS);
    }
    RT.push_back(r);
  }
  CHECK(RT.size() >= 1 && RT[0].goal == "p12", "the first route must be the p12 snapshot");
  const int NR = RT.size() + 1;  // route 0 = ours (T1), route r >= 1 = RT[r - 1]
  CHECK(NR <= 16, "too many routes");
  printf("scan2 %s %s: stages 1+2 <= %d; route 0 ours T1 <= %d", metricName(MET), mode.c_str(), T, Tm);
  for (int r = 1; r < NR; r++)
    printf("; route %d %s %s/le%d%s%s", r, RT[r - 1].goal.c_str(), RT[r - 1].dir.c_str(), RT[r - 1].L, RT[r - 1].good.empty() ? "" : " good ",
           RT[r - 1].good.c_str());
  printf("; %d threads\n", NT);
  loadOrBuild(MET, mode == "check", false);  // T1 (and PM for the IDA* heuristics of mode check)
  const u32 ALLR = (1u << NR) - 1;
  // masks evaluated: 0 = all routes, 1 + r = all routes but route r
  const int NMK = 1 + NR;
  vector<u32> MK(NMK);
  MK[0] = ALLR;
  for (int r = 0; r < NR; r++) MK[1 + r] = ALLR & ~(1u << r);
  auto routeName = [&](int r) { return r == 0 ? string("ours") : RT[r - 1].goal + "/" + RT[r - 1].dir + "/le" + to_string(RT[r - 1].L); };

  if (mode == "check") {
    const long N = ac > 6 ? atol(av[6]) : 1000;
    const u64 seed = ac > 7 ? strtoull(av[7], 0, 10) : 1;
    buildTA();
    vector<u64> U = readList(outPath);
    vector<u64> SRC;
    if (getenv("SC_LIST")) SRC = readList(getenv("SC_LIST"));
    Bits P;
    P.load(home + RT[0].dir + "/le" + to_string(RT[0].L) + ".bits");
    mt19937_64 rng(seed);
    vector<pair<u64, int>> smp;
    for (long i = 0; i < N / 2 && !U.empty(); i++) smp.push_back({U[rng() % U.size()], 1});
    while ((long)smp.size() < N) {
      if (!SRC.empty()) {
        smp.push_back({SRC[rng() % SRC.size()], 0});
        continue;
      }
      u64 gi = rng() % (NROWS * (u64)PERROW);
      if (!P.get(gi) && isCanon(gi)) smp.push_back({gi, 0});
    }
    printf("check: %zu classes (%ld from the list of %zu)  (%.0fs, %.2f GB)\n", smp.size(), N / 2, U.size(), el(), footprint() / 1e9);
    auto routeI = [&](u32 Pp, u32 sp, u32 Q, int p) {
      if (Tm >= 0 && T1[idx1(Pp, sp)] <= Tm) return true;
      St s{Pp, sp, Q, 0, (u8)p};
      for (const Route& r : RT)
        if (within(r.g, s, r.L)) return true;
      return false;
    };
    atomic<long> bad(0), nUnc(0), nCov(0);
    par(smp.size(), 1, [&](size_t z0, size_t z1, int) {
      for (size_t z = z0; z < z1; z++) {
        u64 gi = smp[z].first;
        u32 a, a1, b;
        int p;
        decode(gi, a, a1, b, p);
        u32 c = ALL ^ a ^ b;
        St x{a, a1, b, 0, (u8)p};
        bool paperA = within(0, x, RT[0].L);  // must be false: a candidate
        auto all70 = [&](u32 Pp) {
          for (u32 k = 0; k < 70; k++)
            if (!routeI(Pp, pdep24(U4of8[k], Pp), a, p)) return false;
          return true;
        };
        bool cov = routeI(a, a1, b, p) || all70(b) || all70(c);
        bool inU = binary_search(U.begin(), U.end(), gi);
        (cov ? nCov : nUnc)++;
        if ((paperA && SRC.empty()) || cov == inU) {  // with SC_LIST a listed class may have the p12 route (then it is covered)
          bad++;
          printf("CHECK MISMATCH class %llu: paper route of A %d, covered (IDA*) %d, in the list %d\n", (unsigned long long)gi, paperA, cov, inU);
        }
      }
    });
    printf("CHECK %s: %zu classes, %ld covered and %ld uncovered by IDA*; mismatches %ld  (%.0fs, %.2f GB)\n", bad ? "FAILED" : "PASSED",
           smp.size(), nCov.load(), nUnc.load(), bad.load(), el(), footprint() / 1e9);
    return 0;
  }
  CHECK(mode == "scan" || mode == "splits", "mode scan, check or splits");
  vector<Bits> SN(NR - 1);
  for (int r = 1; r < NR; r++) SN[r - 1].load(home + RT[r - 1].dir + "/le" + to_string(RT[r - 1].L) + ".bits");
  if (mode == "splits") {
    // For N classes of SC_LIST, drawn exactly as decode_list.cpp draws them (same seed = same classes, same order): whether pair A has a
    // route, and the splits s of b and of c (the 70 4-subsets) for which the class (P = b or c, s, Q = a, p) has NO route.  These are the
    // only sub-classes a certificate of route B or C has to treat; all other splits already have a route of the scan.
    CHECK(getenv("SC_LIST"), "mode splits needs SC_LIST");
    vector<u64> U = readList(getenv("SC_LIST"));
    const long N = ac > 6 ? atol(av[6]) : 200;
    const u64 seed = ac > 7 ? strtoull(av[7], 0, 10) : 1;
    vector<u64> pick;
    if (N > 0 && N < (long)U.size()) {
      mt19937_64 rng(seed);
      set<size_t> st;
      while ((long)st.size() < N) st.insert(rng() % U.size());
      for (size_t i : st) pick.push_back(U[i]);
    } else
      pick = U;
    FILE* o = fopen(outPath.c_str(), "w");
    CHECK(o, "cannot write %s", outPath.c_str());
    auto routes = [&](u32 Pp, u32 sp, u32 Q, int p) {
      u32 ms = Tm >= 0 && T1[idx1(Pp, sp)] <= Tm ? 1u : 0u;
      u64 g = canonIdx(Pp, sp, Q, p);
      for (int r = 1; r < NR; r++)
        if (SN[r - 1].get(g)) ms |= 1u << r;
      return ms;
    };
    map<int, long> hb, hc;
    long nA = 0;
    for (u64 gi : pick) {
      u32 a, a1, b;
      int p;
      decode(gi, a, a1, b, p);
      u32 c = ALL ^ a ^ b;
      bool okA = routes(a, a1, b, p) != 0;
      nA += okA;
      vector<u32> fb, fc;
      for (u32 k = 0; k < 70; k++) {
        u32 sb = pdep24(U4of8[k], b), sc = pdep24(U4of8[k], c);
        if (!routes(b, sb, a, p)) fb.push_back(sb);
        if (!routes(c, sc, a, p)) fc.push_back(sc);
      }
      hb[fb.size()]++, hc[fc.size()]++;
      fprintf(o, "SPL %llu %06x %06x %06x %d A %d nb %zu nc %zu B", (unsigned long long)gi, a, a1, b, p, (int)okA, fb.size(), fc.size());
      for (u32 x : fb) fprintf(o, " %06x", x);
      fprintf(o, " C");
      for (u32 x : fc) fprintf(o, " %06x", x);
      fprintf(o, "\n");
    }
    fclose(o);
    printf("splits: %zu classes of %zu (seed %llu): pair A has a route in %ld (must be 0 for an uncovered list); failing splits of b:",
           pick.size(), U.size(), (unsigned long long)seed, nA);
    for (auto& x : hb) printf(" %d:%ld", x.first, x.second);
    printf("; of c:");
    for (auto& x : hc) printf(" %d:%ld", x.first, x.second);
    printf("\nwrote %s  (%.0fs, %.2f GB)\n", outPath.c_str(), el(), footprint() / 1e9);
    return 0;
  }
  Bits SPL;
  int splitL = -1;
  if (const char* e = getenv("SC_SPLIT")) {
    vector<string> f = splitStr(e, ':');
    CHECK(f.size() == 2, "SC_SPLIT dir:L");
    splitL = atoi(f[1].c_str());
    SPL.load(home + f[0] + "/le" + f[1] + ".bits");
  }
  vector<u64> C, W;  // the p12 layers: candidates = classes beyond L
  CHECK(readLayers(home + RT[0].dir + "/layers.txt", C, W), "layers.txt of %s", RT[0].dir.c_str());
  u64 wantC = 0, wantW = 0;
  for (size_t d = RT[0].L + 1; d < C.size(); d++) wantC += C[d], wantW += W[d];
  vector<u64> LIST;
  if (getenv("SC_LIST")) LIST = readList(getenv("SC_LIST"));
  const u64 MAXLIST = getenv("SC_MAXLIST") ? strtoull(getenv("SC_MAXLIST"), 0, 10) : 100000000ull;
  printf("loaded %d snapshots%s%s; candidates expected %llu classes (raw %llu)  (%.0fs, %.2f GB)\n", NR - 1,
         splitL >= 0 ? ", split snapshot" : "", LIST.empty() ? "" : (", list of " + to_string(LIST.size()) + " classes").c_str(),
         (unsigned long long)wantC, (unsigned long long)wantW, el(), footprint() / 1e9);
  // bit j of the result (j in need): every split of pair Pp has a route in mask MK[j]
  auto pairOK = [&](u32 Pp, u32 Q, int p, u32 need) {
    u32 ok = need;
    for (u32 k = 0; k < 70 && ok; k++) {
      u32 sp = pdep24(U4of8[k], Pp);
      u32 ms = Tm >= 0 && T1[idx1(Pp, sp)] <= Tm ? 1u : 0u;
      u64 g = canonIdx(Pp, sp, Q, p);
      for (int r = 1; r < NR; r++)
        if (SN[r - 1].get(g)) ms |= 1u << r;
      for (int j = 0; j < NMK; j++)
        if (ok >> j & 1 && !(ms & MK[j])) ok &= ~(1u << j);
    }
    return ok;
  };
  // tallies [split 0/1][k]: 0 candidates, 1 A covered, 2 B (A fails), 3 C (A, B fail), 4 UNCOVERED, 5 uncovered without switching,
  // 6 + r uncovered without route r;  also 6 + NR: A covered by route r first ... (kept simple: per-route A counts in AR)
  const int NK = 6 + NR;
  struct Tal {
    u64 n[2][24] = {}, w[2][24] = {}, ar[2][16] = {};
  };
  vector<Tal> TL(NT);
  vector<vector<u64>> UNC(NT);
  atomic<u64> nonCanon(0), listed(0), dropped(0);
  auto handle = [&](u64 gi, bool known, int t) {
    // known: gi is a canonical candidate (from SC_LIST)
    u32 maskA = 0;
    for (int r = 1; r < NR; r++)
      if (SN[r - 1].get(gi)) maskA |= 1u << r;
    // enumeration: candidates have no p12 bit by construction; a listed class (SC_LIST, e.g. the uncovered list of a smaller T) may have
    // the p12 route at this T, and is then covered by pair A
    CHECK(known || !(maskA & 2), "class %llu has the p12 route: not a candidate", (unsigned long long)gi);
    if (!maskA && !known && !isCanon(gi)) {
      nonCanon++;
      return;
    }
    u32 a, a1, b;
    int p;
    decode(gi, a, a1, b, p);
    if (Tm >= 0 && T1[idx1(a, a1)] <= Tm) maskA |= 1;
    u32 c = ALL ^ a ^ b;
    u64 wt = trivialRow(gi / PERROW) ? 192 : weightOf(gi);
    int sp = splitL >= 0 && SPL.get(gi) ? 0 : 1;
    Tal& tl = TL[t];
    auto add = [&](int k) { tl.n[sp][k]++, tl.w[sp][k] += wt; };
    add(0);
    for (int r = 0; r < NR; r++)
      if (maskA >> r & 1) {
        tl.ar[sp][r]++;
        break;
      }
    // coverage for each mask
    u32 okA = 0;
    for (int j = 0; j < NMK; j++)
      if (maskA & MK[j]) okA |= 1u << j;
    const u32 FULL = (1u << NMK) - 1;
    u32 okB = okA == FULL ? 0 : pairOK(b, a, p, FULL & ~okA);
    u32 okC = (okA | okB) == FULL ? 0 : pairOK(c, a, p, FULL & ~(okA | okB));
    u32 cov = okA | okB | okC;
    if (okA & 1) add(1);
    else if (okB & 1) add(2);
    else if (okC & 1) add(3);
    else {
      add(4);
      if (UNC[t].size() < MAXLIST / NT) UNC[t].push_back(gi);
      else dropped++;
    }
    if (!(maskA & ALLR)) add(5);
    for (int r = 0; r < NR; r++)
      if (!(cov >> (1 + r) & 1)) add(6 + r);
  };
  if (!LIST.empty()) {
    par(LIST.size(), 1, [&](size_t z0, size_t z1, int t) {
      for (size_t z = z0; z < z1; z++) handle(LIST[z], true, t), listed++;
    });
  } else {
    const Bits& P = SN[0];
    par(NROWS, 1, [&](size_t r0, size_t r1, int t) {
      for (size_t row = r0; row < r1; row++) {
        const u64* pb = &P.v[row * BPR];
        for (u32 wi = 0; wi < BPR; wi++) {
          u64 z = ~pb[wi];
          if (wi == BPR - 1) z &= (PERROW % 64) ? (1ull << (PERROW % 64)) - 1 : ~0ull;
          for (; z; z &= z - 1) handle(row * PERROW + wi * 64 + __builtin_ctzll(z), false, t);
        }
      }
    });
  }
  Tal all;
  for (auto& x : TL)
    for (int s = 0; s < 2; s++) {
      for (int k = 0; k < NK; k++) all.n[s][k] += x.n[s][k], all.w[s][k] += x.w[s][k];
      for (int r = 0; r < NR; r++) all.ar[s][r] += x.ar[s][r];
    }
  auto tot = [&](int k, bool w) { return w ? all.w[0][k] + all.w[1][k] : all.n[0][k] + all.n[1][k]; };
  if (LIST.empty()) {
    printf("candidates (p12 d > %d): %llu classes, raw %llu; expected from layers.txt %llu, raw %llu: %s; non-canonical slots skipped %llu\n",
           RT[0].L, (unsigned long long)tot(0, false), (unsigned long long)tot(0, true), (unsigned long long)wantC, (unsigned long long)wantW,
           tot(0, false) == wantC && tot(0, true) == wantW ? "EQUAL" : "DIFFERENT", (unsigned long long)nonCanon.load());
    CHECK(tot(0, false) == wantC && tot(0, true) == wantW, "candidate count");
  } else
    printf("scanned the %llu listed classes\n", (unsigned long long)listed.load());
  vector<string> NM = {"candidates", "A covered", "B for all 70 splits (A fails)", "C for all 70 splits (A, B fail)", "UNCOVERED",
                       "uncovered without switching"};
  for (int r = 0; r < NR; r++) NM.push_back("uncovered without route " + to_string(r));
  for (int k = 0; k < NK; k++) {
    printf("  %-34s %13llu classes  raw %17llu", NM[k].c_str(), (unsigned long long)tot(k, false), (unsigned long long)tot(k, true));
    if (splitL >= 0)
      printf("   (within le%d: %llu, beyond: %llu)", splitL, (unsigned long long)all.n[0][k], (unsigned long long)all.n[1][k]);
    printf("\n");
  }
  for (int r = 0; r < NR; r++)
    printf("  A covered first by route %d (%s): %llu classes\n", r, routeName(r).c_str(), (unsigned long long)(all.ar[0][r] + all.ar[1][r]));
  CHECK(tot(0, false) == tot(1, false) + tot(2, false) + tot(3, false) + tot(4, false), "tally");
  printf("UNCOVERED %s stages 1+2 <= %d: %llu classes, raw %llu = %.6f%% of all %llu raw stage-1' states\n", metricName(MET), T,
         (unsigned long long)tot(4, false), (unsigned long long)tot(4, true), 100.0 * tot(4, true) / EXPECT_RAW, (unsigned long long)EXPECT_RAW);
  vector<u64> U;
  for (auto& v : UNC) U.insert(U.end(), v.begin(), v.end()), vector<u64>().swap(v);
  sort(U.begin(), U.end());
  if (dropped) printf("LIST INCOMPLETE: %llu uncovered classes beyond SC_MAXLIST were counted but not stored\n", (unsigned long long)dropped.load());
  saveVec(outPath, U.data(), U.size() * 8);
  printf("wrote %s (%zu classes)  (%.0fs, %.2f GB)\n", outPath.c_str(), U.size(), el(), footprint() / 1e9);
  return 0;
}
