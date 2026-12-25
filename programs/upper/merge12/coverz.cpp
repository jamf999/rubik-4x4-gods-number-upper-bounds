// coverz.cpp -- exact use of the 2,048 legal wing labellings in stage 2: which columns are good for D moves?
// Used for Computation 6.5 of the paper (prove 9, design ext47: every column with one of the 12 patterns is good for 9 moves).
// ../paper_combo/pilot/coverz_desc.cpp drives the same search for the lists of good columns (Computations 6.1 and 8.2).
//
//
//   ./coverz METRIC DESIGN prove D [K N]   is every real position solved within D moves by at least one legal labelling?
//                                          (only column classes k with k % N == K, to split the work)
//   ./coverz METRIC DESIGN selftest D N     checks of this program: planted bad matchings, brute force on small cases
//   ./coverz METRIC DESIGN lookup D0 D1       reads lines "STATE S UD FB p d" of states with known distances and compares d with the tables
//   ./coverz METRIC DESIGN sample D0 D1 N  shortest stage 2 over all labellings, for N random real positions
// Input: the files R_<metric>_<design>_<depth>.bin written by stage2z (S2_SAVE).  S2_NODES = search limit per column (default 2e9), S2_SECONDS = time limit,
// S2_STOP=1 = stop at the first bad matching;
// columns not finished within them are reported as undecided.
//
// A real position, as far as stage 2 can see it, is a column q = (C, FB, p) together with the wings.  The 12 edge pairs occupy 12
// disjoint pairs of wing positions: a perfect matching M of the 24 positions.  A labelling picks one wing of every pair, so its
// wing set S is a transversal of M.  Legal labellings differ from the home labelling in an even number of pairs.  For given M,
// swapping the labels of one pair changes the sign of the map  (home position -> position) computed from S; that sign
// must be the real wing parity p.  So the 2,048 legal labellings are exactly the transversals S of M with sgn(M,S) = p.
//
// D moves suffice for every real position iff no column q has a "bad" matching: one whose 2,048 legal transversals are all
// unreached at depth D.  (stages.cpp tests a sufficient condition only: fewer than 2,048 unreached wing sets in the column.)
//
// SEARCH.  Let S0 = the smaller position of every pair of M.  Either S0 is legal (case 0: every even number of swaps from S0 gives a
// legal S) or every odd number of swaps does (case 1).  The program runs over all 208,012 possible S0 and both cases, and assigns
// partners t > s to the elements s of S0 one at a time.  With pairs w1..wj assigned, all S0 ^ (even / odd subsets of w1..wj) must
// be unreached.  Candidates that violate this are removed at once, and the element with the fewest candidates is assigned next.
// A complete assignment is a bad matching iff sgn(M,S0) = p (case 0) or p^1 (case 1).
#include "s2common.h"
#include <cmath>
#include <random>

struct Table {  // reached sets of one depth, columns with FB in the 12-orbit (S2_ALLFB=1: in any of the 35 classes)
  Model& M; int nf; size_t B; vector<u8> d;
  Table(Model& m, const string& dir, int depth) : M(m), nf(m.startFB().size()), B(((size_t)m.NC * m.startFB().size() * 2 + 7) / 8) {
    string fn = dir + "/R_" + METN[M.met] + "_" + M.tag() + "_" + to_string(depth) + ".bin"; size_t n = B * M.NR; CHECK(footprint() + n + 100000000 < MEM_CAP, "table does not fit");
    d.resize(n); FILE* f = fopen(fn.c_str(), "rb"); CHECK(f, "cannot open %s", fn.c_str()); CHECK(fread(d.data(), 1, n, f) == n && fgetc(f) == EOF, "size of %s", fn.c_str()); fclose(f);
  }
  bool bit(u32 row, size_t col) const { return d[row * B + (col >> 3)] >> (col & 7) & 1; }
};
struct Cols {  // column (c, i, p) -> number (c*nf + i)*2 + p, action of A, classes
  Model& M; int nf; vector<int> fl, pos; vector<vector<u32>> act;  // act[a][c*nf+i]
  struct K { int c, i, p, size; }; vector<K> cl;
  Cols(Model& m) : M(m), nf(m.startFB().size()), fl(m.startFB()), pos(m.NF, -1) {
    for (int i = 0; i < nf; i++) pos[fl[i]] = i;
    for (int a = 0; a < 32; a++) { vector<u32> v; for (int c = 0; c < M.NC; c++) for (int i = 0; i < nf; i++) { int f = pos[M.fA[a][fl[i]]]; CHECK(f >= 0, "FB orbit"); v.push_back(M.cA[a][c] * nf + f); } act.push_back(v); }
    vector<bool> seen(M.NC * nf, false); int tot = 0;
    for (int q = 0; q < M.NC * nf; q++) if (!seen[q]) { int n = 0; for (int a = 0; a < 32; a++) if (!seen[act[a][q]]) { seen[act[a][q]] = true; n++; } for (int p = 0; p < 2; p++) cl.push_back({q / nf, q % nf, p, n}); tot += n; }
    CHECK(tot == M.NC * nf, "column classes");
  }
};
static int signMS(const u8* s, const u8* t) {  // s[k], t[k] = positions of the k-th pair, s labelled low
  static const vector<int> lows = [] { vector<int> v; for (int i = 0; i < 24; i++) if (LOW >> i & 1) v.push_back(i); return v; }();
  u8 p[24]; for (int k = 0; k < 12; k++) { p[lows[k]] = s[k]; p[PARTNER[lows[k]]] = t[k]; } return sgnp(p);
}

static const double DEADLINE = getenv("S2_SECONDS") ? atof(getenv("S2_SECONDS")) : 1e18;  // stop after this many seconds; unfinished columns count as undecided
struct Search {
  const Model& M; vector<u64> bm; int p = 0; u64 nodes = 0, looks = 0, limit; bool bad = false, over = false; u8 badS[12], badT[12]; int badCase = 0; u64 wrongSign = 0;
  double density = 0; int ord[24];  // ord = order of the positions that defines "smaller"; any order is correct, a good one is faster
  u32 S0; int cas; u32 sb[12], tb[12]; u8 sp[12], tp[12]; u32 E[2048], O[2048]; int nE, nO; int asg[12];
  Search(const Model& m, u64 lim) : M(m), bm(2704156 / 64 + 1), limit(lim) { for (int i = 0; i < 24; i++) ord[i] = i; }
  bool reached(u32 s) const { u32 i = M.base[s >> 12] + M.rk[s & 4095]; return bm[i >> 6] >> (i & 63) & 1; }
  void mark(u32 s, bool v) { u32 i = M.rank(s); if (v) bm[i >> 6] |= 1ull << (i & 63); else bm[i >> 6] &= ~(1ull << (i & 63)); }
  void reset(int parity) { p = parity; nodes = looks = wrongSign = 0; bad = over = false; }
  void load(const Table& t, const Cols& C, const Cols::K& k) {
    fill(bm.begin(), bm.end(), 0); u32 col[32]; for (int a = 0; a < 32; a++) col[a] = C.act[a][k.c * C.nf + k.i] * 2 + k.p; u64 n = 0;
    for (u32 i = 0; i < M.sets.size(); i++) { u32 c = M.cls[i]; if (t.bit(c >> 5, col[c & 31])) bm[i >> 6] |= 1ull << (i & 63), n++; } density = n / 2704156.0; reset(k.p);
  }
  // direct count of the legal transversals of a matching that are reached
  int legalReached(const u8* s, const u8* t) const { u32 s0 = 0; int n = 0, tot = 0; for (int i = 0; i < 12; i++) s0 |= 1u << s[i]; int par = signMS(s, t) ^ p;
    for (u32 k = 0; k < 4096; k++) if ((__builtin_popcount(k) & 1) == par) { u32 x = s0; for (int i = 0; i < 12; i++) if (k >> i & 1) x ^= 1u << s[i] | 1u << t[i]; tot++; n += reached(x); } CHECK(tot == 2048, "labellings"); return n; }
  // unS, unT = unassigned elements; cand[i] = possible partners of s_i
  bool dfs(u32 unS, u32 unT, const u16* cand) {
    if (++nodes > limit || (!(nodes & 0xffff) && el() > DEADLINE)) { over = true; return true; }
    if (!unS) { u8 s[12], t[12]; for (int i = 0; i < 12; i++) { s[i] = sp[i]; t[i] = tp[asg[i]]; } if (signMS(s, t) != (p ^ cas)) { wrongSign++; return false; }
      memcpy(badS, s, 12); memcpy(badT, t, 12); badCase = cas; bad = true; CHECK(!legalReached(s, t), "reported matching is not bad"); return true; }
    int best = -1, bn = 99; for (u32 v = unS; v; v &= v - 1) { int i = __builtin_ctz(v), n = __builtin_popcount(cand[i]); if (n < bn) bn = n, best = i; }
    const int e0 = nE, o0 = nO;
    for (u32 v = cand[best]; v; v &= v - 1) {
      int q = __builtin_ctz(v); u32 w = sb[best] | tb[q]; asg[best] = q;
      for (int k = 0; k < o0; k++) E[e0 + k] = O[k] ^ w;
      for (int k = 0; k < e0; k++) O[o0 + k] = E[k] ^ w;
      nE = e0 + o0; nO = o0 + e0;
      const u32* L = cas ? E + e0 : O + o0; int nL = cas ? o0 : e0;   // sets S0 ^ L[k] ^ (new pair) must be unreached; these L[k] contain w
      u16 c2[12]; u32 uS = unS & ~(1u << best), uT = unT & ~(1u << q), any = 0; bool ok = true;
      for (u32 x = uS; x && ok; x &= x - 1) { int i = __builtin_ctz(x); u32 c = cand[i] & uT, keep = 0;
        for (u32 y = c; y; y &= y - 1) { int r = __builtin_ctz(y); u32 b = S0 ^ sb[i] ^ tb[r]; bool hit = false; for (int k = 0; k < nL; k++) { looks++; if (reached(b ^ L[k])) { hit = true; break; } } if (!hit) keep |= 1u << r; }
        c2[i] = keep; any |= keep; ok = keep; }
      if (ok && (uT & ~any)) ok = false;
      if (ok && dfs(uS, uT, c2)) return true;
      nE = e0; nO = o0;
    }
    return false;
  }
  void root(u32 x, int c) {  // x = S0 as a set of ranks in the order ord
    u32 s = 0; int a = 0, b = 0, sr[12], tr[12]; for (int i = 0; i < 24; i++) if (x >> i & 1) { s |= 1u << ord[i]; sr[a] = i; sp[a] = ord[i]; sb[a++] = 1u << ord[i]; } else { tr[b] = i; tp[b] = ord[i]; tb[b++] = 1u << ord[i]; }
    if (!c && reached(s)) return;
    S0 = s; cas = c; u16 cand[12]; for (int i = 0; i < 12; i++) { u32 m = 0; for (int j = 0; j < 12; j++) if (tr[j] > sr[i] && !(c && (looks++, reached(s ^ sb[i] ^ tb[j])))) m |= 1u << j; if (!m) return; cand[i] = m; }
    E[0] = 0; nE = 1; nO = 0; dfs(4095, 4095, cand);
  }
  // Try a few random orders on a sample of roots and keep the cheapest.  A bad matching met on the way ends the search.
  void tune(const vector<u32>& B, int tries, int sample) {
    mt19937 g(7); vector<u32> smp; for (int i = 0; i < sample; i++) smp.push_back(B[g() % B.size()]); u64 best = ~0ull; int keep[24];
    for (int z = 0; z < tries && !bad && !over; z++) { if (z) shuffle(ord, ord + 24, g); u64 l0 = looks; for (u32 x : smp) for (int c = 0; c < 2 && !bad && !over && looks - l0 < best; c++) root(x, c); if (looks - l0 < best) best = looks - l0, memcpy(keep, ord, sizeof ord); }
    memcpy(ord, keep, sizeof ord);
  }
  void all(const vector<u32>& B) { for (int c = 0; c < 2 && !bad && !over; c++) for (u32 x : B) { root(x, c); if (bad || over) break; } }
};
static vector<u32> ballots() { vector<u32> v; function<void(int, int, u32)> f = [&](int i, int o, u32 s) { int c = i - o; if (i == 24) { v.push_back(s); return; } if (o < 12) f(i + 1, o + 1, s | 1u << i); if (c < o) f(i + 1, o, s); }; f(0, 0, 0); CHECK(v.size() == 208012, "Catalan number"); return v; }

int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0); if (ac < 5) { printf("usage: %s METRIC DESIGN prove D [K N] | sample D0 D1 N\n", av[0]); return 2; }
  int met = atoi(av[1]), des = -1; for (int i = 0; i < 4; i++) if (!strcmp(av[2], DESN[i])) des = i; CHECK(met >= 0 && met < 3 && des >= 0, "metric 0..2, design old2, old4, ext or ext47"); printf("start columns: %s\n", ALLFB ? "all 35 FB classes (all 70 F/B patterns)" : "FB in the 12-orbit"); startWatchdog();
  Model M(met, (Design)des); Cols C(M); string dir = getenv("S2_DIR") ? getenv("S2_DIR") : "."; string cmd = av[3];
  if (cmd == "lookup") {  // lookup D0 D1 < lines "STATE S UD FB p d" of solve_ext ... fixed: compare d with the tables
    int d0 = atoi(av[4]), d1 = atoi(av[5]); vector<unique_ptr<Table>> t; for (int d = d0; d <= d1; d++) t.emplace_back(new Table(M, dir, d)); char w[16]; u32 S, ud, fb; int p, d, n = 0, bad = 0; map<int, int> hist, inf;
    while (scanf("%15s %u %u %u %d %d", w, &S, &ud, &fb, &p, &d) == 6) { CHECK(!strcmp(w, "STATE") && __builtin_popcount(S) == 12, "input"); int f = C.pos[M.fidx(fb)]; CHECK(f >= 0, "FB pattern not in the 12-orbit");
      size_t q = M.cidx(ud) * C.nf + f; u32 c = M.cls[M.rank(S)]; size_t col = C.act[c & 31][q] * 2 + p; int e = 0; while (e < (int)t.size() && !t[e]->bit(c >> 5, col)) e++;
      bool ok = d < 0 ? e == (int)t.size() : d <= d0 ? e == 0 : d <= d1 ? e == d - d0 : e == (int)t.size(); n++; bad += !ok; hist[d]++; if (d > d0 && d <= d1) inf[d]++; if (!ok) printf("MISMATCH S=%u UD=%u FB=%u p=%d: search %d, tables %s%d\n", S, ud, fb, p, d, e == (int)t.size() ? ">" : "", e == (int)t.size() ? d1 : d0 + e); }
    printf("%s %s lookup: %d states, %d mismatches; exact distances (home labelling):", METN[met], DESN[des], n, bad); for (auto& x : hist) printf(" %d:%d", x.first, x.second); printf("; checked layer by layer (depth %d..%d): %d\n", d0 + 1, d1, [&] { int z = 0; for (auto& x : inf) z += x.second; return z; }()); return bad != 0;
  }
  if (cmd == "sample") {
    int d0 = atoi(av[4]), d1 = atoi(av[5]); long N = atol(av[6]); vector<unique_ptr<Table>> t; for (int d = d0; d <= d1; d++) t.emplace_back(new Table(M, dir, d));
    vector<vector<u64>> h(T, vector<u64>(d1 - d0 + 2, 0)), one = h; vector<double> hits(t.size(), 0);
    par(N, [&](size_t a, size_t b, int th) { mt19937_64 g(12345 + a); for (size_t z = a; z < b; z++) {
        u8 pi[24]; for (int i = 0; i < 24; i++) pi[i] = i; for (int i = 23; i > 0; i--) swap(pi[i], pi[g() % (i + 1)]);
        int q = g() % (M.NC * C.nf), p = g() & 1; if (signMS(pi, pi + 12) != p) swap(pi[0], pi[12]); CHECK(signMS(pi, pi + 12) == p, "sign");
        u32 s0 = 0; for (int i = 0; i < 12; i++) s0 |= 1u << pi[i]; size_t best = t.size(), first = t.size();
        for (u32 k = 0; k < 4096; k++) if (!(__builtin_popcount(k) & 1)) { u32 s = s0; for (int i = 0; i < 12; i++) if (k >> i & 1) s ^= 1u << pi[i] | 1u << pi[12 + i]; u32 c = M.cls[M.rank(s)]; size_t col = C.act[c & 31][q] * 2 + p; size_t d = 0; while (d < (k ? best : t.size()) && !t[d]->bit(c >> 5, col)) d++; if (!k) first = d; best = min(best, d); }
        h[th][best]++; one[th][first]++; } });
    printf("%s %s, %ld random real positions\n depth   one fixed labelling   best of the 2,048 labellings\n", METN[met], DESN[des], N);
    for (int i = 0; i <= d1 - d0 + 1; i++) { u64 x = 0, y = 0; for (int th = 0; th < T; th++) x += h[th][i], y += one[th][i]; printf(" %s%2d %14.4f%% %22.4f%%\n", i == 0 ? "<=" : i > d1 - d0 ? "> " : "  ", i > d1 - d0 ? d1 : d0 + i, 100.0 * y / N, 100.0 * x / N); }
    return 0;
  }
  vector<u32> B = ballots(); u64 lim = getenv("S2_NODES") ? (u64)atof(getenv("S2_NODES")) : 2000000000ull; mutex mu;
  if (cmd == "selftest") {  // selftest D N: plants bad matchings into real columns, and compares with brute force on small embedded cases
    int d = atoi(av[4]), N = atoi(av[5]); Table t(M, dir, d); atomic<int> okA(0), okB(0), nBad(0), other(0);
    par(N, [&](size_t a, size_t b, int) { for (size_t z = a; z < b; z++) { mt19937_64 g(99 + z); Search S(M, lim); auto& k = C.cl[g() % C.cl.size()]; S.load(t, C, k); u8 pi[24]; for (int i = 0; i < 24; i++) pi[i] = i; shuffle(pi, pi + 24, g);
        S.tune(B, 6, 300); S.all(B); if (S.bad || S.over) { other++; continue; }  // only columns without a bad matching of their own
        int before = S.legalReached(pi, pi + 12), par = signMS(pi, pi + 12) ^ S.p; u32 s0 = 0; for (int i = 0; i < 12; i++) s0 |= 1u << pi[i];
        for (u32 q = 0; q < 4096; q++) if ((__builtin_popcount(q) & 1) == par) { u32 x = s0; for (int i = 0; i < 12; i++) if (q >> i & 1) x ^= 1u << pi[i] | 1u << pi[12 + i]; S.mark(x, false); }
        CHECK(before > 0, "planted matching was bad already"); shuffle(S.ord, S.ord + 24, g); S.reset(S.p); S.all(B); CHECK(S.bad, "planted bad matching not found"); set<pair<int, int>> A1, A2; for (int i = 0; i < 12; i++) { A1.insert(minmax(pi[i], pi[12 + i])); A2.insert(minmax(S.badS[i], S.badT[i])); } CHECK(A1 == A2, "another matching found"); okA++; } }, 1);
    printf("planted: %d of %d planted bad matchings found (%d columns skipped: bad matching of their own or limit)\n", (int)okA, N, (int)other);
    par(40 * N, [&](size_t a, size_t b, int) { for (size_t z = a; z < b; z++) { mt19937_64 g(12345 + z); Search S(M, lim); int n = 8 + 2 * (g() % 3), par = g() & 1; int perm[24]; for (int i = 0; i < 24; i++) perm[i] = i; shuffle(perm, perm + 24, g);
        // positions perm[n..23] are tied in fixed pairs: every set that splits one of these pairs wrongly is reached, so only the other n positions are free
        vector<pair<int, int>> tied; for (int i = n; i < 24; i += 2) tied.push_back({perm[i], perm[i + 1]}); double rho = (0.3 + (g() % 1000) / 700.0) * log(n == 8 ? 105 : n == 10 ? 945 : 10395) / 2048; uniform_real_distribution<> U(0, 1);
        for (u32 x : M.sets) { bool split = true; for (auto& t2 : tied) split &= (x >> t2.first & 1) != (x >> t2.second & 1); S.mark(x, !split || U(g) < rho); }
        S.reset(par); int cnt = 0; function<void(u32, vector<pair<int, int>>&)> rec = [&](u32 left, vector<pair<int, int>>& P) { if (!left) { u8 s[12], t2[12]; for (int i = 0; i < 12; i++) s[i] = P[i].first, t2[i] = P[i].second; cnt += !S.legalReached(s, t2); return; }
          int i = __builtin_ctz(left); for (u32 v = left & (left - 1); v; v &= v - 1) { int j = __builtin_ctz(v); P.push_back({perm[i], perm[j]}); rec(left & ~(1u << i) & ~(1u << j), P); P.pop_back(); } };
        vector<pair<int, int>> P = tied; rec((1u << n) - 1, P); shuffle(S.ord, S.ord + 24, g); S.all(B); CHECK(!S.over && S.bad == (cnt > 0), "brute force: %d bad matchings, search says %d", cnt, S.bad); okB++; nBad += cnt > 0; } }, 1);
    printf("small cases: search agrees with brute force in %d of %d cases (%d of them with a bad matching)\n", (int)okB, 40 * N, (int)nBad); return 0;
  }
  CHECK(cmd == "prove", "command"); int d = atoi(av[4]); int K = ac > 6 ? atoi(av[5]) : 0, N = ac > 6 ? atoi(av[6]) : 1; Table t(M, dir, d);
  // columns with the smallest reached share first: they are the likeliest to have a bad matching
  const bool skip12 = getenv("S2_SKIP12") && atoi(getenv("S2_SKIP12")); if (skip12) printf("S2_SKIP12=1: only column classes whose F/B pattern is outside the 12-orbit\n");
  vector<pair<double, int>> todo; for (size_t k = 0; k < C.cl.size(); k++) if ((int)(k % N) == K && !(skip12 && count(M.f12.begin(), M.f12.end(), C.fl[C.cl[k].i]))) todo.push_back({0, (int)k}); CHECK(!todo.empty(), "no columns");
  { vector<vector<u64>> z(T, vector<u64>((size_t)M.NC * C.nf * 2, 0)); par(M.NR, [&](size_t a, size_t b, int th) { for (size_t r = a; r < b; r++) for (size_t q = 0; q < z[th].size(); q++) z[th][q] += t.bit(r, q) ? M.orb[r] : 0; });
    for (auto& x : todo) { auto& k = C.cl[x.second]; for (int a = 0; a < 32; a++) for (int th = 0; th < T; th++) x.first += z[th][C.act[a][k.c * C.nf + k.i] * 2 + k.p] / 32.0 / 2704156; } sort(todo.begin(), todo.end()); }
  printf("%s %s depth %d: %zu column classes (%zu in this part), smallest reached share %.4f%%\n", METN[met], DESN[des], d, C.cl.size(), todo.size(), 100 * todo[0].first);
  atomic<u64> nodes(0), looks(0), wrong(0); int cov = 0, badc = 0, open = 0, done = 0; double worst = 0, lowest = 2; bool verbose = getenv("S2_VERBOSE"), stop = getenv("S2_STOP"); double next = 30;
  par(todo.size(), [&](size_t a, size_t b, int) { static thread_local unique_ptr<Search> S; if (!S) S.reset(new Search(M, lim)); for (size_t z = a; z < b; z++) { auto& k = C.cl[todo[z].second]; double t0 = el(); { lock_guard<mutex> g(mu); if (t0 > DEADLINE || (stop && badc)) { done++; open++; continue; } }
      S->load(t, C, k); CHECK(fabs(S->density - todo[z].first) < 1e-9, "reached share"); for (int i = 0; i < 24; i++) S->ord[i] = i; if (S->density < 0.8) S->tune(B, 16, 250); S->all(B);
      double dt = el() - t0; nodes += S->nodes; looks += S->looks; wrong += S->wrongSign; lock_guard<mutex> g(mu); done++; (S->bad ? badc : S->over ? open : cov)++; worst = max(worst, dt); if (!S->bad && !S->over) lowest = min(lowest, S->density);
      if ((S->bad && badc <= 5) || (S->over && open <= 5) || verbose) { printf(" column c=%d i=%d p=%d (x%d) reached %.4f%%: %s, %llu nodes, %.1f s", k.c, k.i, k.p, k.size, 100 * S->density, S->bad ? "BAD MATCHING" : S->over ? "undecided" : "covered", S->nodes, dt); if (S->bad) { printf(" "); for (int i = 0; i < 12; i++) printf(" %d-%d", S->badS[i], S->badT[i]); printf(" case %d\n BADMATCH %d %u %u %d", S->badCase, met, M.cu[k.c], M.fu[C.fl[k.i]], k.p); for (int i = 0; i < 12; i++) printf(" %d %d", S->badS[i], S->badT[i]); } printf("\n"); }
      if (el() > next) { next = el() + 60; printf("   %d of %zu columns, %.0f s\n", done, todo.size(), el()); } } }, 1);
  printf("RESULT %s %s depth %d part %d/%d: %d covered, %d with a bad matching, %d undecided | lowest reached share among covered columns %.3f%% | complete matchings rejected only by the sign rule: %llu | %.3g nodes, %.3g lookups, slowest column %.1f s, total %.0f s, %.2f GB\n", METN[met], DESN[des], d, K, N, cov, badc, open, 100 * lowest, (u64)wrong, (double)nodes, (double)looks, worst, el(), peakMem / 1e9);
}
