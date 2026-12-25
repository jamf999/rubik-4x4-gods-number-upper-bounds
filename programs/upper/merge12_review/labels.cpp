// labels.cpp -- the exact labelling test of stage 2 on the column files of layers.cpp, own program.
//   labels test                                     self-tests (small cases against brute force, planted bad pairings on 24 places)
//   labels METRIC SET DIR p12|all D [max=K]         one column of every symmetry class; stop after K bad classes (default: never)
//          env PLANT=n: control, makes a random pairing bad in every 23rd class (the run must then report all of them)
//   labels sample METRIC SET DIR p12|all D N SEED   N random labelled states with what the table says, for pos.cpp
//   labels tail METRIC SET DIR D                    all columns that still have an entry beyond D, from the tail list
//
// WHAT IS DECIDED.  A real position at the start of stage 2 has centres (C, F), a wing permutation of parity p, and a perfect matching M of
// the 24 wing places (places of the two wings of each edge type).  A labelling calls one wing of each type "low"; S = places of the low
// wings.  The 3x3x3 stage needs an even number of flipped edge pairs, so the legal labellings are the 2,048 with sgn(M, S) = p, where
// sgn(M, S) is the parity of  LOW place of type t -> place of its low wing, HIGH place of type t -> place of its high wing.
// The position is within D iff some legal S has (S, C, F, p) within D.  BAD = all 2,048 legal S are beyond D.
// SEARCH.  U = sets S beyond D.  Pairs {a, b} are fixed one at a time (a = the last free place, b = any other).  With some pairs fixed, a
// choice takes one place of each fixed pair, its parity e = number of b's.  Z_e = { T in the free places : (choice + T) in U for EVERY choice
// of parity e }.  Start: Z_0 = U, Z_1 = everything.  New pair (a, b): Z'_e = { T : T + a in Z_e and T + b in Z_(1-e) }.
// With n pairs left, a bad M needs 2^(n-1) sets in Z_0 and as many in Z_1 (its transversals of either parity): fewer -> no bad M below.
// All 23 x 21 x 19 ... pairings are covered, because a is always free and every b is tried.
#include "com.h"
#include <cmath>
#include <array>
#include <fcntl.h>
#include <functional>
#include <map>
#include <random>
#include <set>
#include <sys/mman.h>
#include <sys/stat.h>
using namespace std;
static int LOWH[12], HIGHH[12];                                          // LOW and HIGH home place of type t
static int permSign(const int* from, const int* to, int k) { int s = 0; for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) s ^= (from[i] < from[j]) != (to[i] < to[j]); return s; }
static int sgn(const int (*pr)[2], int n, const int* lo, const int* hi) { int f[24], t[24]; for (int i = 0; i < n; i++) { f[2 * i] = lo[i]; t[2 * i] = pr[i][0]; f[2 * i + 1] = hi[i]; t[2 * i + 1] = pr[i][1]; } return permSign(f, t, 2 * n); }
// the legal labellings of a REAL wing permutation with this matching and parity: LOW-home and HIGH-home wing of each type, an even number of flips
static vector<u32> legalSets(const int (*pr)[2], int n, int p, const int* lo, const int* hi) { int q[12][2]; for (int i = 0; i < n; i++) q[i][0] = pr[i][0], q[i][1] = pr[i][1]; if (sgn(q, n, lo, hi) != p) swap(q[0][0], q[0][1]); NEED(sgn(q, n, lo, hi) == p, "sign");
  vector<u32> r; for (u32 f = 0; f < 1u << n; f++) if (!(pop(f) & 1)) { u32 s = 0; for (int i = 0; i < n; i++) s |= 1u << q[i][f >> i & 1]; r.push_back(s); } return r; }

static struct Leaf { int pr[15][3][2]; u64 E[15], O[15]; Leaf() { int k = 0; for (int b = 1; b < 6; b++) { int r[4], n = 0; for (int i = 1; i < 6; i++) if (i != b) r[n++] = i; for (int c = 1; c < 4; c++) { int s[2], m = 0; for (int i = 1; i < 4; i++) if (i != c) s[m++] = r[i];
        int q[3][2] = {{0, b}, {r[0], r[c]}, {s[0], s[1]}}; memcpy(pr[k], q, sizeof q); E[k] = O[k] = 0; for (int f = 0; f < 8; f++) { int x = 0; for (int i = 0; i < 3; i++) x |= 1 << q[i][f >> i & 1]; (pop(f) & 1 ? O[k] : E[k]) |= 1ull << x; } k++; } } } } LEAF;

// Z'(x) = up[b = 0](x) & lo[b = 1](x);  up, lo: tables on places 0..N-2 (the halves with a in / a out), place N-2 takes the position j of b
static inline u32 child(const u64* __restrict up, const u64* __restrict lo, u64* __restrict out, int N, int j) {
  const size_t Q = 1ull << (N - 8); const u64 *uL = up, *uH = up + Q, *lL = lo, *lH = lo + Q;
  if (j == N - 2) { for (size_t w = 0; w < Q; w++) out[w] = uL[w] & lH[w]; }
  else if (j < 6) { static const u64 LM[6] = {0x5555555555555555ull, 0x3333333333333333ull, 0x0f0f0f0f0f0f0f0full, 0x00ff00ff00ff00ffull, 0x0000ffff0000ffffull, 0x00000000ffffffffull}; const u64 m = LM[j]; const int s = 1 << j;
    for (size_t w = 0; w < Q; w++) out[w] = ((uL[w] & m) | (uH[w] & m) << s) & ((lL[w] >> s & m) | (lH[w] & ~m)); }
  else { const size_t t = 1ull << (j - 6); for (size_t w = 0; w < Q; w += 2 * t) for (size_t q = w; q < w + t; q++) { out[q] = uL[q] & lL[q + t]; out[q + t] = uH[q] & lH[q + t]; } }
  u64 n = 0; for (size_t w = 0; w < Q; w++) n += __builtin_popcountll(out[w]); return n;
}
struct Search {
  int n0, p = 0, pl[13][24], pr[12][2]; vector<u64> Z[13][2]; const int *lo, *hi; u64 nodes = 0;
  Search(int n, const int* l, const int* h) : n0(n), lo(l), hi(h) { for (int k = 3; k <= n; k++) for (auto& z : Z[k]) z.assign(1ull << (2 * k - 6), 0); }
  u64* U() { return Z[n0][0].data(); }                                    // the caller fills it: bit S = 1 iff S is beyond D
  bool bad(int par) { p = par; nodes = 0; fill(Z[n0][1].begin(), Z[n0][1].end(), ~0ull); for (int i = 0; i < 2 * n0; i++) pl[n0][i] = i; return go(n0); }
  bool leaf() { nodes++; const u64 z[2] = {Z[3][0][0], Z[3][1][0]}; for (int m = 0; m < 15; m++) for (int e = 0; e < 2; e++) if ((z[e] & LEAF.E[m]) == LEAF.E[m] && (z[1 - e] & LEAF.O[m]) == LEAF.O[m]) { for (int i = 0; i < 3; i++) for (int k = 0; k < 2; k++) pr[n0 - 3 + i][k] = pl[3][LEAF.pr[m][i][k]]; if ((sgn(pr, n0, lo, hi) ^ p) == e) return true; } return false; }
  bool go(int n) { if (n == 3) return leaf(); nodes++; const int N = 2 * n; const u64 *z0 = Z[n][0].data(), *z1 = Z[n][1].data(); const size_t H = 1ull << (N - 7); u64 *o0 = Z[n - 1][0].data(), *o1 = Z[n - 1][1].data(); const u32 need = 1u << (n - 2);
    for (int j = N - 2; j >= 0; j--) { if (child(z0 + H, z1, o0, N, j) < need || child(z1 + H, z0, o1, N, j) < need) continue; memcpy(pl[n - 1], pl[n], (N - 2) * sizeof(int)); if (j != N - 2) pl[n - 1][j] = pl[n][N - 2]; pr[n0 - n][0] = pl[n][N - 1]; pr[n0 - n][1] = pl[n][j]; if (go(n - 1)) return true; }
    return false; }
  bool bit(u32 s) const { return Z[n0][0][s >> 6] >> (s & 63) & 1; }
};
template <class F> static bool allMatchings(int N, F f) { int pr[12][2]; function<bool(u32, int)> rec = [&](u32 used, int k) { if (2 * k == N) return f(pr); int a = 0; while (used >> a & 1) a++; for (int b = a + 1; b < N; b++) if (!(used >> b & 1)) { pr[k][0] = a; pr[k][1] = b; if (rec(used | 1u << a | 1u << b, k + 1)) return true; } return false; }; return rec(0, 0); }

static void selfTest() {
  mt19937_64 R(20261224);
  for (int n = 4; n <= 6; n++) { const int N = 2 * n, T = n == 6 ? 300 : 3000; vector<u32> all; for (u32 s = 0; s < 1u << N; s++) if (pop(s) == n) all.push_back(s); Search S(n, nullptr, nullptr); int got = 0;
    for (int t = 0; t < T; t++) { int h[24], lo[12], hi[12]; for (int i = 0; i < N; i++) h[i] = i; shuffle(h, h + N, R); for (int i = 0; i < n; i++) lo[i] = h[2 * i], hi[i] = h[2 * i + 1]; S.lo = lo; S.hi = hi; int p = R() & 1; double dens = (n == 4 ? 0.45 : n == 5 ? 0.57 : 0.70) + (n == 4 ? 0.2 : n == 5 ? 0.15 : 0.1) * (t % 100) / 100;
      fill(S.Z[n][0].begin(), S.Z[n][0].end(), 0); for (u32 s : all) if ((R() >> 11) * 0x1p-53 < dens) S.U()[s >> 6] |= 1ull << (s & 63);
      bool brute = allMatchings(N, [&](const int (*pr)[2]) { for (u32 s : legalSets(pr, n, p, lo, hi)) if (!S.bit(s)) return false; return true; }); bool mine = S.bad(p); NEED(mine == brute, "n = %d, case %d: search %d, brute force %d", n, t, mine, brute); if (mine) for (u32 s : legalSets(S.pr, n, p, lo, hi)) NEED(S.bit(s), "reported pairing is not bad"); got += mine; }
    printf("%2d places: %d random tables, search = brute force over all pairings every time (%d with a bad pairing)\n", N, T, got); }
  atomic<int> ok(0); parfor(48, 1, [&](size_t t, int) { mt19937_64 Q(77 + t); Search S(12, LOWH, HIGHH); int h[24]; for (int i = 0; i < 24; i++) h[i] = i; shuffle(h, h + 24, Q); int pr[12][2]; for (int i = 0; i < 12; i++) pr[i][0] = h[2 * i], pr[i][1] = h[2 * i + 1]; int p = t & 1; double dens = 0.05 + 0.6 * (t / 4) / 12.0; auto L = legalSets(pr, 12, p, LOWH, HIGHH);
    for (int mode = 0; mode < 3; mode++) { mt19937_64 Q2(1000 + t); fill(S.Z[12][0].begin(), S.Z[12][0].end(), 0); for (u32 s = 0; s < 1u << 23; s++) if (pop(s) == 12 && (Q2() >> 11) * 0x1p-53 < dens) for (u32 u : {s, ALL24 ^ s}) S.U()[u >> 6] |= 1ull << (u & 63);
      if (mode == 0) for (u32 s : L) S.U()[s >> 6] |= 1ull << (s & 63);                                    // planted: must be found
      if (mode == 1) { for (u32 s : L) S.U()[s >> 6] |= 1ull << (s & 63); u32 s = L[Q() % L.size()]; S.U()[s >> 6] &= ~(1ull << (s & 63)); }   // one labelling reached: must not be found
      if (mode == 2) for (u32 s : legalSets(pr, 12, 1 - p, LOWH, HIGHH)) S.U()[s >> 6] |= 1ull << (s & 63);   // all labellings of the wrong parity: must not be found
      bool r = S.bad(p); NEED(r == (mode == 0), "planted case %zu mode %d: %d", t, mode, r); if (r) { set<pair<int, int>> a, b; for (int i = 0; i < 12; i++) a.insert(minmax(pr[i][0], pr[i][1])), b.insert(minmax(S.pr[i][0], S.pr[i][1])); NEED(a == b, "another pairing found"); } ok++; } });
  printf("24 places: 48 planted pairings (noise 5%% to 60%%) found and equal to the planted one; not found after one labelling is freed, nor with the wrong parity (%d runs)\nself-test OK, %.0f s\n", ok.load(), secs());
}

int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0); memCap(1.5); { int k = 0; for (int i = 0; i < 24; i++) if (M_LOW >> i & 1) { NEED(!(M_LOW >> M_PART[i] & 1), "partner"); LOWH[k] = i; HIGHH[k++] = M_PART[i]; } NEED(k == 12, "LOW"); }
  if (ac == 2 && string(av[1]) == "test") { selfTest(); return 0; }
  const bool sample = ac == 9 && string(av[1]) == "sample"; const int sN = sample ? atoi(av[7]) : 0, sSeed = sample ? atoi(av[8]) : 0; if (sample) av++, ac -= 3;
  const bool tail = ac == 6 && string(av[1]) == "tail"; if (tail) av++, ac--; NEED(ac >= 5, "usage"); const int met = atoi(av[1]), mset = atoi(av[2]); const string dir = av[3], tag = tail ? "tail" : av[4]; const int D = atoi(av[tail ? 4 : 5]); int maxBad = 1 << 30; for (int i = 6; i < ac; i++) { NEED(!strncmp(av[i], "max=", 4), "argument %s", av[i]); maxBad = atoi(av[i] + 4); }
  // rows, cells and pattern classes exactly as layers.cpp numbers them, rebuilt here from their description
  vector<int> g16; for (int s = 0; s < 48; s++) if (Pos(SYMM[s].x)(M_FB) == M_FB) g16.push_back(s); NEED(g16.size() == 16, "symmetries"); vector<Pos> gw, gx, gi; for (int s : g16) { gw.emplace_back(SYMM[s].w); gx.emplace_back(SYMM[s].x); u8 v[24]; for (int k = 0; k < 24; k++) v[SYMM[s].w[k]] = k; gi.emplace_back(v); }
  vector<u32> rep; { vector<bool> seen(1 << 24); for (u32 s = 0; s < 1u << 24; s++) if (pop(s) == 12 && !seen[s]) { rep.push_back(s); for (auto& g : gw) { u32 t = g(s); seen[t] = seen[ALL24 ^ t] = true; } } } const size_t NR = rep.size(), W = (NR + 63) / 64; NEED(NR == 86048, "rows");
  const u32 SP = M_UD | M_RL; vector<int> ci(65536, -1), fi(256, -1); vector<u32> cm, fm; for (int v = 0; v < 65536; v++) if (pop(v) == 8 && ci[v] < 0) { ci[v] = ci[v ^ 65535] = cm.size(); cm.push_back(spread(v, SP)); } for (int v = 0; v < 256; v++) if (pop(v) == 4 && fi[v] < 0) { fi[v] = fi[v ^ 255] = fm.size(); fm.push_back(spread(v, M_FB)); }
  auto cx = [&](u32 m) { return ci[pack(m, SP)]; }; auto fx = [&](u32 m) { return fi[pack(m, M_FB)]; }; vector<int> f12; for (u32 q : M_P12) if (!count(f12.begin(), f12.end(), fx(q))) f12.push_back(fx(q)); sort(f12.begin(), f12.end());
  const int NC = cm.size(), NF = fm.size(); vector<int> slot(NF, -1); vector<int> fl; if (tag == "p12") fl = f12; else for (int f = 0; f < NF; f++) fl.push_back(f); for (size_t i = 0; i < fl.size(); i++) slot[fl[i]] = i;
  // classes of columns (C, F, p) under the 16 symmetries (p is kept) and the complements of C and F
  struct Col { int c, f, p, size; }; vector<Col> cl; { vector<bool> seen(NC * NF); for (int c = 0; c < NC; c++) for (int f : fl) if (!seen[c * NF + f]) { int n = 0; for (auto& g : gx) { int k = cx(g(cm[c])) * NF + fx(g(fm[f])); if (!seen[k]) seen[k] = true, n++; } for (int p = 0; p < 2; p++) cl.push_back({c, f, p, n}); } }
  const double colStates = 2704156.0; double covers = 0; for (auto& k : cl) covers += k.size; NEED(covers == 2.0 * NC * fl.size(), "classes");
  vector<u32> back(16 * NR); parfor(16, 1, [&](size_t g, int) { for (size_t r = 0; r < NR; r++) back[g * NR + r] = gi[g](rep[r]); });    // g^-1 of the row representative
  map<array<int, 3>, vector<u32>> tl; const u64* F = nullptr;
  if (tail) { string n = dir + "/tail_" + METRIC[met] + to_string(mset) + "_" + to_string(D) + ".txt"; FILE* f = fopen(n.c_str(), "r"); NEED(f, "no %s", n.c_str()); u32 s, c, q; int p; long k = 0; while (fscanf(f, "%u %u %u %d", &s, &c, &q, &p) == 4) { k++; for (size_t g = 0; g < 16; g++) { auto& v = tl[{cx(gx[g](c)), fx(gx[g](q)), p}]; u32 t = gw[g](s); v.push_back(t); v.push_back(ALL24 ^ t); } } fclose(f); printf("%ld entries of the tail list\n", k); vector<Col> k2; for (auto& k : cl) if (tl.count({k.c, k.f, k.p})) k2.push_back(k); cl = k2; }
  else { string n = dir + "/col_" + METRIC[met] + to_string(mset) + "_" + tag + "_" + to_string(D) + ".bin"; int fd = open(n.c_str(), O_RDONLY); struct stat st; NEED(fd >= 0 && !fstat(fd, &st), "no %s", n.c_str()); NEED((size_t)st.st_size == NC * fl.size() * 2 * W * 8, "size of %s", n.c_str()); void* m = mmap(0, st.st_size, PROT_READ, MAP_SHARED, fd, 0); NEED(m != MAP_FAILED, "mmap"); F = (const u64*)m; }
  printf("%s, %d moves, depth %d, patterns %s: %zu column classes (C, F, p) for %.0f columns\n", METRIC[met], mset, D, tag.c_str(), cl.size(), tail ? 0.0 : covers);
  if (sample) {                                                          // random labelled states, half within D and half beyond, for pos.cpp
    mt19937_64 R(sSeed); int in = 0, out = 0; while (in + out < sN) { u32 S, C, v; do S = R() & ALL24; while (pop(S) != 12); do v = R() & 65535; while (pop(v) != 8); C = spread(v, SP); do v = R() & 255; while (pop(v) != 4 || slot[fi[v]] < 0); u32 Fm = spread(v, M_FB); int p = R() & 1, res = -1;
      for (int g = 0; g < 16; g++) { u32 t = gw[g](S); t = min(t, ALL24 ^ t); auto it = lower_bound(rep.begin(), rep.end(), t); if (it == rep.end() || *it != t) continue; size_t r = it - rep.begin(); int b = F[(((size_t)cx(gx[g](C)) * fl.size() + slot[fx(gx[g](Fm))]) * 2 + p) * W + r / 64] >> (r % 64) & 1; NEED(res < 0 || res == b, "two symmetries that reach the row disagree"); res = b; } NEED(res >= 0, "row");
      if ((res ? in : out) >= sN / 2) continue; (res ? in : out)++; printf("ST %u %u %u %d\n#EXPECT %s %d\n", S, C, Fm, p, res ? "<=" : ">", D); }
    return 0; }
  const int plant = getenv("PLANT") ? atoi(getenv("PLANT")) : 0; if (plant) puts("PLANT: control run, a random pairing is made bad in every 23rd class; all of them must be reported");
  vector<Search*> se; for (int t = 0; t < THREADS; t++) se.push_back(new Search(12, LOWH, HIGHH)); vector<u64> beyond(cl.size()), nodes(cl.size()); vector<float> tm(cl.size()); vector<char> st(cl.size(), 0); atomic<int> nbad(0), done(0); mutex mu; vector<string> lines; double last = 0;
  parfor(cl.size(), 1, [&](size_t i, int t) { if (nbad >= maxBad) return; double t0 = secs(); Search& S = *se[t]; const Col& k = cl[i]; u64* U = S.U(); memset(U, 0, 1 << 21); auto set1 = [&](u32 s) { U[s >> 6] |= 1ull << (s & 63); };
    if (tail) { for (u32 s : tl.at({k.c, k.f, k.p})) set1(s); }
    else for (int g = 0; g < 16; g++) { const u64* v = F + (((size_t)cx(gx[g](cm[k.c])) * fl.size() + slot[fx(gx[g](fm[k.f]))]) * 2 + k.p) * W; const u32* b = &back[g * NR]; for (size_t w = 0; w < W; w++) for (u64 z = ~v[w] & (w == W - 1 && NR % 64 ? (1ull << NR % 64) - 1 : ~0ull); z; z &= z - 1) { u32 s = b[w * 64 + __builtin_ctzll(z)]; set1(s); set1(ALL24 ^ s); } }
    if (plant) { if (i % 23 != (size_t)plant % 23) return; mt19937_64 Q(plant * 1000003ull + i); int h[24], pr[12][2]; for (int j = 0; j < 24; j++) h[j] = j; shuffle(h, h + 24, Q); for (int j = 0; j < 12; j++) pr[j][0] = h[2 * j], pr[j][1] = h[2 * j + 1]; for (u32 s : legalSets(pr, 12, k.p, LOWH, HIGHH)) set1(s); }
    u64 n = 0; for (int w = 0; w < 1 << 18; w++) n += __builtin_popcountll(U[w]); beyond[i] = n; S.nodes = 0; bool b = n >= 2048 && S.bad(k.p); nodes[i] = S.nodes; tm[i] = secs() - t0; st[i] = b ? 2 : 1;
    if (b) { for (u32 s : legalSets(S.pr, 12, k.p, LOWH, HIGHH)) NEED(S.bit(s), "a legal labelling of the reported pairing is within the depth"); char h[200]; snprintf(h, 200, "BM %d %u %u", k.p, cm[k.c], fm[k.f]); string l = h; for (auto& q : S.pr) l += " " + to_string(q[0]) + " " + to_string(q[1]); lock_guard<mutex> g(mu); lines.push_back(l); if (!plant) printf("BAD class (C = %u, F = %u, p = %d), %d columns, %llu sets beyond %d of 2704156\n%s\n", cm[k.c], fm[k.f], k.p, k.size, (unsigned long long)n, D, l.c_str()); nbad++; }
    int d = ++done; if (secs() - last > 20) { lock_guard<mutex> g(mu); if (secs() - last > 20) { last = secs(); printf("  %d of %zu classes, %.0f s\n", d, cl.size(), secs()); } } });
  double tot = 0, sumt = 0; u64 worst = 0, nn = 0; size_t cov = 0, bad = 0, wi = 0, slow = 0; long badCols = 0; for (size_t i = 0; i < cl.size(); i++) if (st[i]) { tot += 4.0 * cl[i].size * beyond[i]; nn += nodes[i]; sumt += tm[i]; if (beyond[i] > worst) worst = beyond[i], wi = i; if (tm[i] > tm[slow]) slow = i; (st[i] == 1 ? cov : bad)++; if (st[i] == 2) badCols += cl[i].size; }
  printf("%zu classes tested: %zu covered, %zu bad (%ld columns)%s\n", cov + bad, cov, bad, badCols, cov + bad < cl.size() ? "  -- STOPPED EARLY" : "  -- ALL CLASSES");
  printf("states beyond %d in the tested columns and their images: %.0f\nlowest share within %d: %.3f%% (C = %u, F = %u, p = %d)\n", D, tot, D, 100 - 100.0 * worst / colStates, cm[cl[wi].c], fm[cl[wi].f], cl[wi].p);
  printf("%.3g nodes, slowest class %.1f s, %.0f s of thread time, %.0f s in all, peak %.2f GB\n", (double)nn, tm[slow], sumt, secs(), memPeak / 1e9);
}
