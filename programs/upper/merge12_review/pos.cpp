// pos.cpp -- exact stage 2 length of single real positions; also plain layer counts.  No symmetry, no table of the big search.
//   pos METRIC CARRY A K < lines        CARRY 0: pair A stays on F/B (43 turns).  CARRY 1: any single block turn after which pair A is on SOME axis (47).
//   pos METRIC CARRY layers K           layer sizes 0..K of the plain ball: all states, states with the pattern in P12
// Input:  BM p C F a0 b0 .. a11 b11    the pairs sit on a_k, b_k; wing parity p (pair 0 is swapped if needed)
//         AT h0 .. h23 C F             wing with home h_i at place i
//         ST S C F p                   one labelled state
// Physical turns only: the state is the cube as held; when a block turn carries pair A to another axis the cube is re-gripped by a fixed
// rotation and the turn costs what that ONE block turn costs.  "R L'" is not a move of this program.
// Method: all turn sequences of cost <= A from the position, against a ball of radius K around the goals stored by column (C, F, p).
// Every legal labelling is tried at once: a set S of the ball fits if it holds one wing of each pair, an even number of them home-HIGH.
// Output: "= n" (exact) or "> A+K"; the solution is printed as block turns of the cube held still (no regrip): TURNS m...
#include "com.h"
#include <iostream>
#include <sstream>
using namespace std;
static int met, carry; static const u32 SP = M_UD | M_RL;
static int REGRIP[3];                                                     // rotation that takes axis k to F/B
struct Step { int turn, rot, cost, odd; u8 w[24]; Pos W, X, Wi, Xi; };            // one block turn (0..62), then the regrip rot (or -1)
static vector<Step> steps;
static void mkSteps() { const u32 AXSET[3] = {M_RL, M_UD, M_FB}; for (int a = 0; a < 3; a++) { REGRIP[a] = -1; for (int s = 47; s >= 0; s--) if (SYMM[s].det == 1 && Pos(SYMM[s].x)(AXSET[a]) == M_FB) { REGRIP[a] = s; if (a < 2) break; } } REGRIP[2] = 0;   // deliberately not the rotation of the RL' identity in general
  for (int m = 0; m < 63; m++) { Pos X(TURN[m].x); u32 im = X(M_FB); int a = im == M_FB ? 2 : im == M_UD ? 1 : im == M_RL ? 0 : -1; if (a < 0 || (a < 2 && !carry)) continue; Step s; s.turn = m; s.rot = a == 2 ? -1 : REGRIP[a]; s.cost = TURN[m].cost[met]; s.odd = TURN[m].odd; u8 x[24]; for (int k = 0; k < 24; k++) { s.w[k] = TURN[m].w[k]; x[k] = TURN[m].x[k]; if (s.rot >= 0) { s.w[k] = SYMM[s.rot].w[s.w[k]]; x[k] = SYMM[s.rot].x[x[k]]; } } s.W = Pos(s.w); s.X = Pos(x); u8 wi[24], xi[24]; for (int k = 0; k < 24; k++) { wi[s.w[k]] = k; xi[x[k]] = k; } s.Wi = Pos(wi); s.Xi = Pos(xi); steps.push_back(s); }
  NEED((int)steps.size() == (carry ? 47 : 43), "%zu turns", steps.size()); }
// ---- ball: key = C(16) F(8) p(1) S(24).  Layer d = states from which some step leads into the ball at depth d - cost, so it is
// built with INVERSE steps: a carrying turn has one fixed regrip, and going outward with the steps themselves would miss rotated copies.
static u64 keyOf(u32 S, u32 C, u32 F, int p) { return (u64)pack(C, SP) << 33 | (u64)pack(F, M_FB) << 25 | (u64)p << 24 | S; }
struct Ball { int K; vector<vector<u64>> lay;                            // sorted layers
  static bool in(const vector<u64>& v, u64 k) { return binary_search(v.begin(), v.end(), k); }
  int depth(u64 k) const { for (size_t d = 0; d < lay.size(); d++) if (in(lay[d], k)) return d; return -1; }
  Ball(int K_) : K(K_) { vector<vector<u32>> cx, fx; for (auto& s : steps) { vector<u32> a(65536), b(256); for (u32 v = 0; v < 65536; v++) a[v] = pack(s.Xi(spread(v, SP)), SP); for (u32 v = 0; v < 256; v++) b[v] = pack(s.Xi(spread(v, M_FB)), M_FB); cx.push_back(a); fx.push_back(b); }
    vector<u64> g; for (u32 S : {M_LOW, ALL24 ^ M_LOW}) for (u32 C : {M_UD, M_RL}) for (u32 F : M_P12) g.push_back(keyOf(S, C, F, 0)); sort(g.begin(), g.end()); lay.push_back(g);
    for (int d = 1; d <= K; d++) { vector<vector<vector<u64>>> part(THREADS, vector<vector<u64>>(256));     // split by the top 8 of the 16 C bits, so parts are ordered
      for (int c = 1; c <= 2; c++) if (d >= c) { auto& L = lay[d - c]; parfor(L.size(), 4096, [&](size_t i, int t) { u64 k = L[i]; for (size_t s = 0; s < steps.size(); s++) if (steps[s].cost == c) { u64 q = (u64)cx[s][k >> 33] << 33 | (u64)fx[s][k >> 25 & 255] << 25 | ((k >> 24 & 1) ^ steps[s].odd) << 24 | steps[s].Wi(k & ALL24); part[t][q >> 41].push_back(q); } }); }
      vector<vector<u64>> done(256); parfor(256, 1, [&](size_t b, int) { vector<u64> v; for (auto& p : part) { v.insert(v.end(), p[b].begin(), p[b].end()); vector<u64>().swap(p[b]); } sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end()); auto old = [&](u64 k) { for (int e = max(0, d - 4); e < d; e++) if (in(lay[e], k)) return true; return false; }; v.erase(remove_if(v.begin(), v.end(), old), v.end()); v.shrink_to_fit(); done[b] = std::move(v); });   // turns are reversible with cost <= 2: a repeat is at most 2 layers back; 4 are checked
      vector<u64> all; size_t n = 0; for (auto& v : done) n += v.size(); all.reserve(n); for (auto& v : done) { all.insert(all.end(), v.begin(), v.end()); vector<u64>().swap(v); } lay.push_back(std::move(all)); } } };
// ---- runs: everything one can do about one axis (as held), cheapest turns, up to rotations of the whole cube
struct Run { int cost, odd, axAfter; u8 w[24]; Pos X; vector<int> turns; int rot; };
static vector<Run> runs[3];
static void mkRuns() { for (int ax = 0; ax < 3; ax++) { vector<int> c(256, 99); vector<vector<int>> how(256); c[0] = 0; auto add = [&](int v, const Turn& t) { int o = 0; for (int l = 0; l < 4; l++) o |= ((v >> 2 * l & 3) + (t.i <= l && l <= t.j ? t.t : 0) & 3) << 2 * l; return o; };
    auto okA = [&](int v) { int a = v >> 2 & 3, b = v >> 4 & 3; return ax == 2 || (carry ? (a - b) % 2 == 0 : a % 2 == 0 && b % 2 == 0); };       // pair A on an axis (on F/B) with the layers at v
    for (int d = 0; d < 12; d++) for (int v = 0; v < 256; v++) if (c[v] == d) for (int m = 0; m < 63; m++) if (TURN[m].ax == ax) { int u = add(v, TURN[m]); if (okA(u) && d + TURN[m].cost[met] < c[u]) { c[u] = d + TURN[m].cost[met]; how[u] = how[v]; how[u].push_back(m); } }
    vector<bool> seen(256, false); for (int v = 0; v < 256; v++) if (c[v] < 99 && !seen[v]) { int b = v; bool id = false; for (int r = 0; r < 4; r++) { int u = 0; for (int l = 0; l < 4; l++) u |= ((v >> 2 * l & 3) + r & 3) << 2 * l; id |= u == 0; if (c[u] < 99) { seen[u] = true; if (c[u] < c[b]) b = u; } } if (id) continue;
        Run q; q.cost = c[b]; q.turns = how[b]; q.odd = 0; u8 x[24]; for (int k = 0; k < 24; k++) q.w[k] = x[k] = k; for (int m : q.turns) { q.odd ^= TURN[m].odd; for (int k = 0; k < 24; k++) { q.w[k] = TURN[m].w[q.w[k]]; x[k] = TURN[m].x[x[k]]; } } u32 im = Pos(x)(M_FB); int a = im == M_FB ? 2 : im == M_UD ? 1 : im == M_RL ? 0 : -1; NEED(a >= 0, "pair A off its axis"); q.rot = a == 2 ? -1 : REGRIP[a]; q.axAfter = ax;
        if (q.rot >= 0) { for (int k = 0; k < 24; k++) { q.w[k] = SYMM[q.rot].w[q.w[k]]; x[k] = SYMM[q.rot].x[x[k]]; } const u32 AXSET[3] = {M_RL, M_UD, M_FB}; u32 z = Pos(SYMM[q.rot].x)(AXSET[ax]); q.axAfter = z == M_RL ? 0 : z == M_UD ? 1 : 2; } q.X = Pos(x); runs[ax].push_back(q); }
    stable_sort(runs[ax].begin(), runs[ax].end(), [](const Run& a, const Run& b) { return a.cost < b.cost; }); } }
struct Node { u8 at[24]; u32 S, C, F; int p; };
int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0); memCap(1.95); NEED(ac == 5, "usage: pos METRIC CARRY A K | pos METRIC CARRY layers K"); met = atoi(av[1]); carry = atoi(av[2]); int K = atoi(av[4]); mkSteps(); mkRuns(); Ball B(K);
  if (string(av[3]) == "layers") { bool ok[256] = {}; for (u32 p : M_P12) ok[pack(p, M_FB)] = true; printf("%s %d turns, plain layers:", METRIC[met], carry ? 47 : 43); for (auto& l : B.lay) printf(" %zu", l.size()); printf(" | pattern in P12:"); for (auto& l : B.lay) { long n = 0; for (u64 k : l) n += ok[k >> 25 & 255]; printf(" %ld", n); } printf("  (%.0f s, %.2f GB)\n", secs(), memPeak / 1e9); return 0; }
  const int A = atoi(av[3]); vector<u32> st((1u << 25) + 1, 0); for (auto& l : B.lay) for (u64 k : l) st[(k >> 24) + 1]++; for (u32 i = 0; i < 1u << 25; i++) st[i + 1] += st[i]; vector<u32> tab(st[1u << 25]); { vector<u32> at(st.begin(), st.end() - 1); for (int d = 0; d <= K; d++) for (u64 k : B.lay[d]) tab[at[k >> 24]++] = (u32)(k & ALL24) | (u32)d << 24; }
  printf("# %s %d turns, ball radius %d (%zu states), runs per axis %zu %zu %zu, complete to %d, %.0f s\n", METRIC[met], carry ? 47 : 43, K, tab.size(), runs[0].size(), runs[1].size(), runs[2].size(), A + K, secs());
  int pairNo[24], low[12], np = 0; for (int k = 0; k < 24; k++) if (M_LOW >> k & 1) { low[np] = k; pairNo[k] = pairNo[M_PART[k]] = np++; } auto sg = [](const u8* a) { int s = 0; for (int i = 0; i < 24; i++) for (int j = i + 1; j < 24; j++) s ^= a[i] > a[j]; return s; };
  string line; int no = 0; vector<int> hist(64, 0);
  while (getline(cin, line)) { if (line.empty() || line[0] == '#') continue; stringstream ss(line); string kind; ss >> kind; Node s; bool fixed = kind == "ST"; s.S = 0; double t0 = secs();
    if (fixed) { ss >> s.S >> s.C >> s.F >> s.p; for (int k = 0; k < 24; k++) s.at[k] = k; } else if (kind == "AT") { for (int k = 0; k < 24; k++) { int h; ss >> h; s.at[k] = h; } ss >> s.C >> s.F; s.p = sg(s.at); }
    else if (kind == "BM") { ss >> s.p >> s.C >> s.F; memset(s.at, 99, 24); int a0 = 0, b0 = 0; for (int k = 0; k < 12; k++) { int a, b; ss >> a >> b; s.at[a] = low[k]; s.at[b] = M_PART[low[k]]; if (!k) a0 = a, b0 = b; } if (sg(s.at) != s.p) swap(s.at[a0], s.at[b0]); NEED(sg(s.at) == s.p, "parity"); } else fail("input %s", line.c_str());
    { u32 u = 0; for (int k = 0; k < 24; k++) u |= 1u << s.at[k]; NEED(!ss.fail() && u == ALL24 && pop(s.C) == 8 && !(s.C & M_FB) && pop(s.F) == 4 && !(s.F & ~M_FB), "input"); }
    struct Best { int d = 99; vector<const Run*> path; u32 S = 0; Node end; }; vector<Best> best(THREADS); atomic<int> bound(99); vector<u64> nodes(THREADS, 0);
    auto apply = [&](const Node& n, const Run& r, Node& m) { for (int k = 0; k < 24; k++) m.at[r.w[k]] = n.at[k]; if (fixed) { m.S = 0; for (u32 v = n.S; v; v &= v - 1) m.S |= 1u << r.w[__builtin_ctz(v)]; } m.C = r.X(n.C); m.F = r.X(n.F); m.p = n.p ^ r.odd; };
    auto look = [&](const Node& n, int c, Best& b, const vector<const Run*>& path) { u32 col = pack(n.C, SP) << 9 | pack(n.F, M_FB) << 1 | n.p; for (u32 i = st[col]; i < st[col + 1]; i++) { int d = c + (tab[i] >> 24); if (d >= b.d || d >= bound) continue; u32 S = tab[i] & ALL24; bool ok; if (fixed) ok = S == n.S; else { u32 got = 0; int hi = 0; for (u32 v = S; v; v &= v - 1) { int h = n.at[__builtin_ctz(v)]; got |= 1u << pairNo[h]; hi ^= !(M_LOW >> h & 1); } ok = got == 4095 && !hi; }
        if (ok) { b.d = d; b.path = path; b.S = S; b.end = n; int o = bound; while (d < o && !bound.compare_exchange_weak(o, d)) {} } } };
    auto go = [&](auto&& self, const Node& n, int c, int last, Best& b, vector<const Run*>& path, u64& nd) -> void { nd++; look(n, c, b, path); for (int ax = 0; ax < 3; ax++) if (ax != last) for (auto& r : runs[ax]) { if (c + r.cost > A) break; Node m; apply(n, r, m); path.push_back(&r); self(self, m, c + r.cost, r.axAfter, b, path, nd); path.pop_back(); } };
    struct Job { const Run *a, *b; int last; }; vector<Job> jobs{{0, 0, -1}}; for (int ax = 0; ax < 3; ax++) for (auto& r : runs[ax]) if (r.cost <= A) { jobs.push_back({&r, 0, r.axAfter}); for (int a2 = 0; a2 < 3; a2++) if (a2 != r.axAfter) for (auto& q : runs[a2]) if (r.cost + q.cost <= A) jobs.push_back({&r, &q, q.axAfter}); }
    parfor(jobs.size(), 1, [&](size_t i, int t) { Node n = s, m; vector<const Run*> path; int c = 0; for (const Run* r : {jobs[i].a, jobs[i].b}) if (r) { apply(n, *r, m); n = m; c += r->cost; path.push_back(r); } if (!jobs[i].b) { nodes[t]++; look(n, c, best[t], path); } else go(go, n, c, jobs[i].last, best[t], path, nodes[t]); });
    Best b; u64 nd = 0; for (int t = 0; t < THREADS; t++) { nd += nodes[t]; if (best[t].d < b.d) b = best[t]; } if (b.d > A + K) { printf("RESULT %d %s > %d  (%llu nodes, %.1f s)\n", no++, kind.c_str(), A + K, nd, secs() - t0); hist[63]++; continue; }
    printf("RESULT %d %s = %d  (%llu nodes, %.1f s)\n", no++, kind.c_str(), b.d, nd, secs() - t0); hist[b.d]++;
    if (fixed) continue;
    // write the solution as turns of the cube held still: a turn made after the regrips Q is the turn Q^-1 m Q of the still cube
    vector<int> held, regr; for (auto* r : b.path) { for (size_t i = 0; i < r->turns.size(); i++) { held.push_back(r->turns[i]); regr.push_back(i + 1 == r->turns.size() ? r->rot : -1); } }
    { u32 S = b.S, C = b.end.C, F = b.end.F; int p = b.end.p, d = B.depth(keyOf(S, C, F, p)); while (d > 0) { bool f = false; for (auto& z : steps) { u32 S2 = z.W(S), C2 = z.X(C), F2 = z.X(F); int e = d >= z.cost ? B.depth(keyOf(S2, C2, F2, p ^ z.odd)) : -1; if (e >= 0 && e == d - z.cost) { S = S2; C = C2; F = F2; p ^= z.odd; d = e; held.push_back(z.turn); regr.push_back(z.rot); f = true; break; } } NEED(f, "ball descent"); } }
    vector<int> still; int cost = 0; u8 qw[24], qx[24], qc[24]; for (int k = 0; k < 24; k++) qw[k] = qx[k] = qc[k] = k;      // Q = all regrips so far, on wings, centres, corners
    for (size_t i = 0; i < held.size(); i++) { int f = -1; u8 iw[24], ix[24], ic[24]; for (int k = 0; k < 24; k++) { iw[qw[k]] = k; ix[qx[k]] = k; ic[qc[k]] = k; }
      for (int m = 0; m < 63 && f < 0; m++) { bool e = true; for (int k = 0; k < 24 && e; k++) e = TURN[m].w[k] == iw[TURN[held[i]].w[qw[k]]] && TURN[m].x[k] == ix[TURN[held[i]].x[qx[k]]] && TURN[m].c[k] == ic[TURN[held[i]].c[qc[k]]]; if (e) f = m; } NEED(f >= 0, "conjugate turn"); still.push_back(f); cost += TURN[f].cost[met];
      if (regr[i] >= 0) for (int k = 0; k < 24; k++) { qw[k] = SYMM[regr[i]].w[qw[k]]; qx[k] = SYMM[regr[i]].x[qx[k]]; qc[k] = SYMM[regr[i]].c[qc[k]]; } }
    NEED(cost == b.d, "solution cost %d, expected %d", cost, b.d); printf("CUBE"); for (int k = 0; k < 24; k++) printf(" %d", s.at[k]); printf(" %u %u\nTURNS", s.C, s.F); for (int m : still) printf(" %d", m); int nr = 0; for (int r : regr) nr += r >= 0; printf("\n# cost %d, %d turns, %d of them carry pair A to another axis\n", cost, (int)still.size(), nr); }
  printf("# lengths:"); for (int d = 0; d < 63; d++) if (hist[d]) printf(" %d:%d", d, hist[d]); if (hist[63]) printf(" >%d:%d", A + K, hist[63]); printf(" | %.0f s, peak %.2f GB\n", secs(), memPeak / 1e9);
}
