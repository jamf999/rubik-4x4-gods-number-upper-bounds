// [In this repository the file is here because the programs in ../btm_compound/ include it: they use its table reader and helper functions.
// The program itself is an earlier attempt and is NOT part of the proof; see the warning below.]
// s12x.cpp -- boundary 1|2 with the 47-move stage 2 (design ext47), BTM.  After a stage 1 of the largest cost (7 moves), can some
// ending of stage 1 of the same cost, together with some legal wing labelling, always put stage 2 within T (= 8)?  If so, stages 1 + 2
// cost at most 15 (7 + 8, or 6 + 9).
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/s12x" s12x.cpp
//   S2_DIR=<folder of R_BTM_ext47_<T>.bin> S2_THREADS=8 [S12_SECONDS=300] nice -n 10 "$TMPDIR/s12x" T [classes | classesL]
//     WARNING (2026-12-24): mode classes is incomplete. One last move per group does not stand for the group; 430 of the
//     15,056 positions one move before the end of stage 1 are missed. A FAIL (as found at T = 8) is valid; a PASS is not a proof.
//     classes   (default) exact search on one column of each symmetry class, against every group of last moves: the test
//     classesL  the same with no other endings: is stage 2 itself within T by the labelling alone?  Controls: T = 9 must pass (as
//               coverz.cpp found), T = 8 must fail.
//   The tables come from  S2_SAVE="8 9" S2_DIR=<folder> stage2z 2 ext47  (stage2z.cpp: 122 s, 5.7 GB).  If the table of depth T + 1 is
//   in the folder too, it is used for a control.  S12_SECONDS: time limit of one search (0 = none); S2_NODES: node limit of one search.
//
// THE ARGUMENT.  Stage 1 is unchanged (the F/B colours on the F/B spots, their pattern in the
// 12-orbit), so its possible last moves and their other endings are those of alt.h; in BTM: 24 last moves in 5 groups.  If a stage 1 of
// least cost ends at E with last move q, every ending g of q (alt.h: any one move of the same cost from the position before, then any
// rotation, that ends at a stage 1 goal) ends at g E at the same cost.  So stages 1 + 2 <= 7 + T if
//   (*) for every position E at a stage 1 goal and every possible last move q, some g E (g = identity or another ending of q) has a
//       legal labelling whose stage 2 state is within T.
// STAGE 2 STATE (s2common.h): (S, C, FB, p).  An ending g acts by (S, C, FB, p) -> (g S, g C, g FB, p + parity of g on the wings); g keeps
// the F/B spots and the 12-orbit of patterns, so g FB is again a column of the table.  The legal labellings of a position are the 2,048
// transversals of sign p of its wing pairing, and g maps them to those of g E.
// THE TEST.  For a column q = (C, FB, p) and a group, a wing pairing is bad if all its 2,048 legal labellings W have (W, q) and every
// (g W, g q) farther than T.  (*) holds iff no column has a bad pairing for any group.  The exact search of coverz.cpp is copied below;
// there it decides the same question for g = identity alone.  Here it runs on "reached by some ending", evaluated lazily from the table.
// A bad pairing it reports is re-checked labelling by labelling, directly from the table.
// SYMMETRY: a symmetry s that keeps the F/B axis (mirrors too) maps a position, its column, its legal labellings and the
// endings of its last move q to those of s E and s q s^-1, and keeps the reached set; so do complementing S, C or FB, which the table
// already identifies.  The groups of last moves are permuted by the 16 symmetries (checked), so one column per class, against every
// group, covers all columns.  [WRONG, 2026-12-24: the groups are permuted, but the one last move tested per group is not;
// see the warning at the top.]
// CHECKS: self-test of the search on planted pairings; the reached start states equal the log of stage2z; the actions built here from
// permutations equal the move tables of the BFS; the frame rotations keep the reached set; with the table of depth T + 1, every move of
// stage 2 that keeps the 12-orbit takes a state within T to one within T + 1 (random states); the 12-orbit of alt.h is the Model's.
// s2common.h and alt.h both define singleOuter, inH2 and inS2 for a BM; argument-dependent lookup would see both, so the copies of
// s2common.h are renamed here (neither file is changed).
#define singleOuter s2c_singleOuter
#define inH2 s2c_inH2
#define inS2 s2c_inS2
#include "s2common.h"
#undef singleOuter
#undef inH2
#undef inS2
#define ALT_NO_UP4
#include "../boundary_tricks/alt.h"
#include <cmath>
#include <random>

static const double JOB_SECONDS = getenv("S12_SECONDS") ? atof(getenv("S12_SECONDS")) : 0;

// ---- from coverz.cpp: table of one depth and the columns
struct Table {  // reached sets of one depth, columns with FB in the 12-orbit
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
static vector<u32> ballots() { vector<u32> v; function<void(int, int, u32)> f = [&](int i, int o, u32 s) { int c = i - o; if (i == 24) { v.push_back(s); return; } if (o < 12) f(i + 1, o + 1, s | 1u << i); if (c < o) f(i + 1, o, s); }; f(0, 0, 0); CHECK(v.size() == 208012, "Catalan number"); return v; }

// ---- stage 2 action of a permutation of the positions (an ending, a rotation or a move)
struct Act { MT w; vector<u32> col; int odd; string nm; };  // col: column c*nf+i -> image column
static alt::Perm permOfBM(const BM& b) { alt::Perm p; memcpy(p.c, b.c, 24); memcpy(p.w, b.w, 24); memcpy(p.x, b.x, 24); return p; }
static Act mkAct(Model& M, Cols& C, const alt::Perm& g, const string& nm) {
  Act a; a.w = mk(g.w); a.nm = nm; a.odd = alt::odd(g.w, 24);
  CHECK(alt::img(g.x, FBs) == FBs, "%s moves the F/B spots", nm.c_str());
  a.col.resize((size_t)M.NC * C.nf);
  for (int c = 0; c < M.NC; c++) { int c2 = M.cidx(alt::img(g.x, M.cu[c]));
    for (int i = 0; i < C.nf; i++) { int f2 = C.pos[M.fidx(alt::img(g.x, M.fu[C.fl[i]]))]; CHECK(f2 >= 0, "%s leaves the 12-orbit", nm.c_str()); a.col[(size_t)c * C.nf + i] = c2 * C.nf + f2; } }
  return a;
}
struct Look {  // is the stage 2 state (S, column q, p) within the depth of the table?
  Model& M; Cols& C; const Table& t;
  bool R(u32 S, u32 q, int p) const { u32 c = M.cls[M.rank(S)]; return t.bit(c >> 5, (size_t)C.act[c & 31][q] * 2 + p); }
};

// ---- the exact search of coverz.cpp; "reached" = some ending (or the identity) puts the labelling within T, evaluated lazily
struct Search {
  const Model& M; const Look& L; const vector<Act>* G = 0; u32 q = 0;
  vector<u64> kn, bm; int p = 0; u64 nodes = 0, looks = 0, evals = 0, limit; double deadline = 1e18; bool bad = false, over = false; u8 badS[12], badT[12]; int badCase = 0; u64 wrongSign = 0;
  int ord[24];  // ord = order of the positions that defines "smaller"; any order is correct, a good one is faster
  u32 S0; int cas; u32 sb[12], tb[12]; u8 sp[12], tp[12]; u32 E[2048], O[2048]; int nE, nO; int asg[12];
  Search(const Model& m, const Look& l, u64 lim) : M(m), L(l), kn(2704156 / 64 + 1), bm(2704156 / 64 + 1), limit(lim) { for (int i = 0; i < 24; i++) ord[i] = i; }
  bool eval(u32 s) { evals++; if (L.R(s, q, p)) return true; for (auto& g : *G) if (L.R(g.w(s), g.col[q], p ^ g.odd)) return true; return false; }
  bool reached(u32 s) { u32 i = M.rank(s); u64 b = 1ull << (i & 63); if (!(kn[i >> 6] & b)) { kn[i >> 6] |= b; if (eval(s)) bm[i >> 6] |= b; } return bm[i >> 6] & b; }
  void mark(u32 s, bool v) { u32 i = M.rank(s); u64 b = 1ull << (i & 63); kn[i >> 6] |= b; if (v) bm[i >> 6] |= b; else bm[i >> 6] &= ~b; }
  void reset(int parity) { p = parity; nodes = looks = evals = wrongSign = 0; bad = over = false; }
  void load(u32 q_, int p_, const vector<Act>* g) { fill(kn.begin(), kn.end(), 0); fill(bm.begin(), bm.end(), 0); q = q_; G = g; reset(p_); }
  // direct count of the legal transversals of a matching that are reached
  int legalReached(const u8* s, const u8* t) { u32 s0 = 0; int n = 0, tot = 0; for (int i = 0; i < 12; i++) s0 |= 1u << s[i]; int par = signMS(s, t) ^ p;
    for (u32 k = 0; k < 4096; k++) if ((__builtin_popcount(k) & 1) == par) { u32 x = s0; for (int i = 0; i < 12; i++) if (k >> i & 1) x ^= 1u << s[i] | 1u << t[i]; tot++; n += reached(x); } CHECK(tot == 2048, "labellings"); return n; }
  // unS, unT = unassigned elements; cand[i] = possible partners of s_i
  bool dfs(u32 unS, u32 unT, const u16* cand) {
    if (++nodes > limit || (!(nodes & 0xffff) && el() > deadline)) { over = true; return true; }
    if (!unS) { u8 s[12], t[12]; for (int i = 0; i < 12; i++) { s[i] = sp[i]; t[i] = tp[asg[i]]; } if (signMS(s, t) != (p ^ cas)) { wrongSign++; return false; }
      memcpy(badS, s, 12); memcpy(badT, t, 12); badCase = cas; bad = true; CHECK(!legalReached(s, t), "reported matching is not bad"); return true; }
    int best = -1, bn = 99; for (u32 v = unS; v; v &= v - 1) { int i = __builtin_ctz(v), n = __builtin_popcount(cand[i]); if (n < bn) bn = n, best = i; }
    const int e0 = nE, o0 = nO;
    for (u32 v = cand[best]; v; v &= v - 1) {
      int q2 = __builtin_ctz(v); u32 w = sb[best] | tb[q2]; asg[best] = q2;
      for (int k = 0; k < o0; k++) E[e0 + k] = O[k] ^ w;
      for (int k = 0; k < e0; k++) O[o0 + k] = E[k] ^ w;
      nE = e0 + o0; nO = o0 + e0;
      const u32* Lk = cas ? E + e0 : O + o0; int nL = cas ? o0 : e0;   // sets S0 ^ Lk[k] ^ (new pair) must be unreached; these Lk[k] contain w
      u16 c2[12]; u32 uS = unS & ~(1u << best), uT = unT & ~(1u << q2), any = 0; bool ok = true;
      for (u32 x = uS; x && ok; x &= x - 1) { int i = __builtin_ctz(x); u32 c = cand[i] & uT, keep = 0;
        for (u32 y = c; y; y &= y - 1) { int r = __builtin_ctz(y); u32 b = S0 ^ sb[i] ^ tb[r]; bool hit = false; for (int k = 0; k < nL; k++) { looks++; if (reached(b ^ Lk[k])) { hit = true; break; } } if (!hit) keep |= 1u << r; }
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

// planted pairings must be found, and no longer after one legal labelling is reached or with the wrong sign (all sets preset: no table)
static void selfTest(const Model& M, const Look& L, const vector<u32>& B) {
  mt19937_64 rng(3); vector<Act> none;
  for (int trial = 0; trial < 6; trial++) {
    Search S(M, L, ~0ull); S.load(0, trial & 1, &none);
    for (u32 i = 0; i < M.sets.size(); i++) S.mark(M.sets[i], rng() % 100 != 0);
    u8 pi[24]; for (int i = 0; i < 24; i++) pi[i] = i; shuffle(pi, pi + 24, rng);
    int par = signMS(pi, pi + 12) ^ S.p; u32 s0 = 0; for (int i = 0; i < 12; i++) s0 |= 1u << pi[i]; vector<u32> legal;
    for (u32 k = 0; k < 4096; k++) if ((__builtin_popcount(k) & 1) == par) { u32 x = s0; for (int i = 0; i < 12; i++) if (k >> i & 1) x ^= 1u << pi[i] | 1u << pi[12 + i]; S.mark(x, false); legal.push_back(x); }
    CHECK(legal.size() == 2048, "self-test: legal labellings");
    Search W = S; W.reset(S.p ^ 1);
    S.all(B); CHECK(S.bad, "self-test: a planted pairing was not found");
    set<pair<int, int>> A1, A2; for (int i = 0; i < 12; i++) { A1.insert(minmax(pi[i], pi[12 + i])); A2.insert(minmax(S.badS[i], S.badT[i])); } CHECK(A1 == A2, "self-test: another pairing found");
    W.all(B); CHECK(!W.bad, "self-test: a pairing of the wrong sign was found");
    S.mark(legal[rng() % 2048], true); S.reset(S.p); S.all(B); CHECK(!S.bad, "self-test: found a pairing after one legal labelling was reached");
  }
  printf("search self-test: 6 planted pairings found; none with the wrong sign or after one labelling is reached\n");
}

int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  CHECK(ac >= 2, "usage: s12x T [classes | classesL]");
  const int TG = atoi(av[1]); const string mode = ac > 2 ? av[2] : "classes";
  CHECK(mode == "classes" || mode == "classesL", "mode %s", mode.c_str());
  CHECK(!ALLFB, "S2_ALLFB must be off: the tables hold the 12-orbit columns");
  startWatchdog();
  Model M(2, EXT47); Cols C(M); vector<u32> B = ballots();
  CHECK(C.nf == 6 && M.NC == 6435, "columns");
  const string dir = getenv("S2_DIR") ? getenv("S2_DIR") : ".";
  const u64 lim = getenv("S2_NODES") ? (u64)atof(getenv("S2_NODES")) : 2000000000ull;
  printf("BTM ext47, target T = %d, mode %s: %zu column classes (C, FB, p); %d threads; time limit per search %s\n", TG, mode.c_str(), C.cl.size(), T,
         JOB_SECONDS > 0 ? (to_string((int)JOB_SECONDS) + " s").c_str() : "none");
  Table t(M, dir, TG); Look L{M, C, t};
  selfTest(M, L, B);

  // control: reached start states, from the table, against the log of stage2z (sums of its "start states ... new" over depths 0..T)
  {
    vector<u64> acc(T, 0); par(M.NR, [&](size_t a, size_t b, int th) { for (size_t r = a; r < b; r++) { u64 n = 0; for (size_t i = 0; i < t.B; i++) n += __builtin_popcount(t.d[r * t.B + i]); acc[th] += n * M.orb[r]; } });
    u64 n = 0; for (u64 x : acc) n += 4 * x;  // a bit stands for C and its complement, FB and its complement
    const u64 want = TG == 8 ? 143840297360ull : TG == 9 ? 736492666168ull : 0;
    printf("start states within %d: %llu of %.0f (%.6f%%)%s\n", TG, (unsigned long long)n, 2704156.0 * 12870 * 24, 100.0 * n / (2704156.0 * 12870 * 24), want ? " = the log of stage2z" : " (no log value for this depth)");
    CHECK(!want || n == want, "the table holds %llu start states within %d, the log %llu", (unsigned long long)n, TG, (unsigned long long)want);
  }
  // control: actions built from permutations equal the BFS move tables (centres, F/B pattern, wing parity) for all kept moves
  for (size_t k = 0; k < M.mv.size(); k++) {
    alt::Perm g = permOfBM(MOVES[M.mv[k].id]);
    CHECK(alt::odd(g.w, 24) == M.mv[k].pf, "move %zu: wing parity", k);
    for (int c = 0; c < M.NC; c++) CHECK(M.cidx(alt::img(g.x, M.cu[c])) == M.cM[k][c], "move %zu: centre action", k);
    for (int f = 0; f < 35; f++) CHECK(M.fidx(alt::img(g.x, M.fu[f])) == M.fM[k][f], "move %zu: F/B action", k);
  }
  printf("actions built from permutations equal the BFS tables for all %zu kept moves\n", M.mv.size());

  alt::Frame F;
  { set<u32> a(F.pat.begin(), F.pat.end()), b(M.pat12.begin(), M.pat12.end()); CHECK(F.pat.size() == 12 && a == b, "the 12-orbit of alt.h differs from the Model's"); }
  // control: with the table of depth T + 1, a move of stage 2 that keeps the 12-orbit takes a state within T to one within T + 1
  {
    string fn = dir + "/R_BTM_ext47_" + to_string(TG + 1) + ".bin";
    if (FILE* f = fopen(fn.c_str(), "rb")) {
      fclose(f);
      Table t2(M, dir, TG + 1); Look L2{M, C, t2}; vector<Act> mv;
      for (auto& m : M.all) { alt::Perm g = permOfBM(MOVES[m.id]); if (F.patOK(g)) mv.push_back(mkAct(M, C, g, "move")); }
      mt19937_64 rng(11); u64 in0 = 0, in1 = 0, edges = 0;
      for (int z = 0; z < 2000000; z++) {
        u32 S = M.sets[rng() % M.sets.size()]; u32 q = rng() % (M.NC * C.nf); int p = rng() & 1;
        bool a0 = L.R(S, q, p), a1 = L2.R(S, q, p); in0 += a0; in1 += a1;
        CHECK(!a0 || a1, "a state within %d is not within %d", TG, TG + 1);
        for (auto& g : mv) { edges++; u32 S2 = g.w(S); u32 q2 = g.col[q]; int p2 = p ^ g.odd;
          CHECK(!a0 || L2.R(S2, q2, p2), "a move takes a state within %d beyond %d", TG, TG + 1);
          CHECK(a1 || !L.R(S2, q2, p2), "a move takes a state beyond %d to one within %d", TG + 1, TG); }
      }
      printf("table %d against table %d: %zu moves keep the 12-orbit; 2,000,000 random states (%.2f%% within %d, %.2f%% within %d), %llu moves: consistent\n", TG, TG + 1, mv.size(),
             100.0 * in0 / 2e6, TG, 100.0 * in1 / 2e6, TG + 1, (unsigned long long)edges);
    } else printf("no table of depth %d in %s: neighbour control skipped\n", TG + 1, dir.c_str());
  }

  // stage 1: frame rotations, possible last moves, their endings
  vector<alt::Perm> R1 = alt::frameRotations(F, alt::B12);
  {
    mt19937_64 rng(7);
    for (auto& r : R1) {
      Act a = mkAct(M, C, r, "rotation");
      for (int z = 0; z < 20000; z++) { u32 S = M.sets[rng() % M.sets.size()]; u32 q = rng() % (M.NC * C.nf); int p = rng() & 1;
        CHECK(L.R(S, q, p) == L.R(a.w(S), a.col[q], p ^ a.odd), "a frame rotation changes the stage 2 depth"); }
    }
    printf("%zu frame rotations keep the reached set (20000 random states each)\n", R1.size());
  }
  const alt::Perm idc = alt::canonical(R1, alt::ident());
  vector<int> lastQ;
  for (int q = 0; q < NBM; q++) if (alt::possibleLast(F, 2, alt::B12, q)) lastQ.push_back(q);
  printf("%zu possible last moves of stage 1\n", lastQ.size());
  map<vector<alt::Perm>, vector<int>> byEnd;  // ending set (relative to P) -> last moves
  for (int q : lastQ) {
    vector<alt::Perm> e;
    for (auto& a : alt::alternatives(F, 2, alt::B12, q)) e.push_back(alt::canonical(R1, alt::after(a.g, alt::ofMove(q))));
    sort(e.begin(), e.end());
    CHECK(unique(e.begin(), e.end()) == e.end(), "repeated ending");
    byEnd[e].push_back(q);
  }
  struct Grp { vector<int> qs; vector<Act> g; vector<alt::Perm> perm; };
  vector<Grp> grp;
  for (auto& [e, qs] : byEnd) {
    Grp G_; G_.qs = qs; int ids = 0;
    printf("  group %zu, last moves", grp.size()); for (int q : qs) printf(" %s", alt::name(q).c_str()); printf(": other endings (from last move %s):", alt::name(qs[0]).c_str());
    for (auto& a : alt::alternatives(F, 2, alt::B12, qs[0])) {
      if (alt::canonical(R1, a.g) == idc) { ids++; continue; }
      string nm = alt::seqName(a.seq) + (a.rot ? " +rot" : "");
      G_.g.push_back(mkAct(M, C, a.g, nm)); G_.perm.push_back(a.g); printf(" [%s]", nm.c_str());
    }
    printf("\n");
    CHECK(ids == 1, "the ending itself is not among the alternatives");
    grp.push_back(std::move(G_));
  }
  // the groups are permuted by the 16 symmetries that keep the F/B axis
  {
    vector<alt::Perm> syms; for (int s = 0; s < 48; s++) if (alt::img(SYM[s].x, FBs) == FBs) syms.push_back(alt::ofSym(s));
    CHECK(syms.size() == 16, "%zu symmetries keep the F/B axis", syms.size());
    for (auto& S_ : syms) { alt::Perm Si = alt::inverse(S_);
      for (auto& [e, qs] : byEnd) { vector<alt::Perm> f; for (auto& x : e) f.push_back(alt::canonical(R1, alt::after(S_, alt::after(x, Si)))); sort(f.begin(), f.end()); CHECK(byEnd.count(f), "the groups are not closed under a symmetry"); } }
    printf("the %zu groups of last moves are permuted by the 16 symmetries that keep the F/B axis\n", byEnd.size());
  }
  vector<Act> none;
  const int NG = mode == "classesL" ? 1 : grp.size();
  auto endings = [&](int k) -> const vector<Act>& { return mode == "classesL" ? none : grp[k].g; };
  auto gname = [&](int k) { return mode == "classesL" ? string("labelling only") : "last move " + alt::name(grp[k].qs[0]); };

  struct Job { int k, g; bool bad = false, over = false; u64 nodes = 0, evals = 0; u8 s[12], t[12]; double sec = 0; };
  vector<Job> jobs;
  // S12_PART="K N": only the column classes k with k % N == K (to split the work, or to time a sample)
  int PK = 0, PN = 1; if (getenv("S12_PART")) CHECK(sscanf(getenv("S12_PART"), "%d %d", &PK, &PN) == 2 && PN >= 1 && PK >= 0 && PK < PN, "S12_PART");
  size_t ncl = 0;
  for (size_t k = 0; k < C.cl.size(); k++) if ((int)(k % PN) == PK) { ncl++; for (int g = 0; g < NG; g++) { Job J; J.k = k; J.g = g; jobs.push_back(J); } }  // groups interleaved
  printf("%zu searches (%zu column classes x %d groups%s)  [%.0fs]\n", jobs.size(), ncl, NG, PN > 1 ? (", part " + to_string(PK) + " of " + to_string(PN)).c_str() : "", el());
  atomic<size_t> nx(0), done(0); mutex mu; double next = el() + 60; int shownBad = 0;
  vector<thread> th;
  for (int ti = 0; ti < T; ti++)
    th.emplace_back([&] {
      unique_ptr<Search> S(new Search(M, L, lim));
      for (;;) {
        size_t j = nx++; if (j >= jobs.size()) return;
        Job& J = jobs[j]; auto& k = C.cl[J.k]; const vector<Act>& G = endings(J.g); const u32 q = k.c * C.nf + k.i;
        double t0 = el();
        S->load(q, k.p, &G); for (int i = 0; i < 24; i++) S->ord[i] = i; S->deadline = JOB_SECONDS > 0 ? t0 + JOB_SECONDS : 1e18;
        S->tune(B, 16, 250); S->all(B);
        J.bad = S->bad; J.over = S->over && !S->bad; J.nodes = S->nodes; J.evals = S->evals; J.sec = el() - t0;
        if (J.bad) {
          memcpy(J.s, S->badS, 12); memcpy(J.t, S->badT, 12);
          // re-check straight from the table: all 2,048 legal labellings, under every ending
          u32 s0 = 0, all = 0; for (int i = 0; i < 12; i++) { s0 |= 1u << J.s[i]; all |= 1u << J.s[i] | 1u << J.t[i]; } CHECK(all == ALL, "re-check: not a pairing");
          int par = signMS(J.s, J.t) ^ k.p, nl = 0;
          for (u32 f = 0; f < 4096; f++) if ((__builtin_popcount(f) & 1) == par) { u32 W = s0; for (int i = 0; i < 12; i++) if (f >> i & 1) W ^= 1u << J.s[i] | 1u << J.t[i]; nl++;
              CHECK(!L.R(W, q, k.p), "re-check: a legal labelling is within T");
              for (auto& g : G) CHECK(!L.R(g.w(W), g.col[q], k.p ^ g.odd), "re-check: an ending is within T"); }
          CHECK(nl == 2048, "re-check: %d legal labellings", nl);
        }
        size_t d = ++done;
        lock_guard<mutex> lk(mu);
        if (J.bad && shownBad < 12) {
          shownBad++;
          printf("  BAD: %s, column class %d (c %d, FB class %d, p %d, %d columns): pairing", gname(J.g).c_str(), J.k, k.c, k.i, k.p, k.size);
          for (int i = 0; i < 12; i++) printf(" %d-%d", J.s[i], J.t[i]);
          printf("  (%llu nodes, %.1f s)\n", (unsigned long long)J.nodes, J.sec);
          // the position E and its other endings g E as BADMATCH lines: each must need more than T
          u32 Cm = M.cu[k.c], Fm = M.fu[C.fl[k.i]];
          printf("  BADMATCH 2 %u %u %d", Cm, Fm, k.p); for (int i = 0; i < 12; i++) printf(" %d %d", J.s[i], J.t[i]); printf("   # E\n");
          for (size_t e = 0; e < G.size(); e++) { const alt::Perm& g = grp[J.g].perm[e];
            printf("  BADMATCH 2 %u %u %d", alt::img(g.x, Cm), alt::img(g.x, Fm), k.p ^ alt::odd(g.w, 24)); for (int i = 0; i < 12; i++) printf(" %d %d", g.w[J.s[i]], g.w[J.t[i]]); printf("   # g E, g = %s\n", G[e].nm.c_str()); }
        }
        if (el() > next) { next = el() + 60; printf("  %zu of %zu searches  [%.0fs, %.2f GB]\n", d, jobs.size(), el(), peakMem / 1e9); }
      }
    });
  for (auto& x : th) x.join();
  // report
  u64 nbad = 0, nund = 0;
  for (int g = 0; g < NG; g++) {
    u64 n = 0, b = 0, u = 0, nodes = 0, ev = 0, wb = 0, wcols = 0; double slow = 0;
    for (auto& J : jobs) if (J.g == g) { n++; b += J.bad; u += J.over; nodes += J.nodes; ev += J.evals; slow = max(slow, J.sec); wcols += C.cl[J.k].size; if (J.bad) wb += C.cl[J.k].size; }
    printf("group %d (%s): %llu column classes searched: %llu with a bad pairing (%llu of %llu columns), %llu undecided; %.3g nodes, %.3g lazy evaluations, slowest %.1f s\n", g, gname(g).c_str(),
           (unsigned long long)n, (unsigned long long)b, (unsigned long long)wb, (unsigned long long)wcols, (unsigned long long)u, (double)nodes, (double)ev, slow);
    nbad += b; nund += u;
  }
  printf("%.0f s, peak footprint %.2f GB\n", el(), peakMem / 1e9);
  if (PN > 1) printf("(part %d of %d only: the verdict below covers these column classes, not all)\n", PK, PN);
  if (mode == "classesL") printf("%s (BTM ext47, labelling only, T = %d): %llu column classes have a pairing whose legal labellings are all farther than %d%s\n", nbad ? "FAILED" : nund ? "UNDECIDED" : "RESULT", TG,
                                 (unsigned long long)nbad, TG, nund ? (", " + to_string(nund) + " undecided").c_str() : "");
  else if (nbad) printf("FAILED (BTM ext47, T = %d): %llu (group, column class) pairs have a pairing that keeps every ending and every legal labelling farther than %d (%llu undecided)\n", TG, (unsigned long long)nbad, TG, (unsigned long long)nund);
  else if (nund) printf("UNDECIDED (BTM ext47, T = %d): %llu searches hit a limit, none found a bad pairing\n", TG, (unsigned long long)nund);
  else if (PN > 1) printf("no bad pairing in this part (BTM ext47, T = %d)\n", TG);
  else printf("RESULT (BTM ext47): after a stage 1 of the largest cost, some ending and some legal labelling put stage 2 within %d, for every position and every last move\n", TG);
  return 0;
}
