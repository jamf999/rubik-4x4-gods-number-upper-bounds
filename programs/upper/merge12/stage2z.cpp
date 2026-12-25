// stage2z.cpp -- exact breadth-first search of stage 2 of the staged 4x4x4 solver, for several sets of moves.
//
//   ./stage2z METRIC DESIGN [MAXDEPTH]        METRIC 0 = SSTM, 1 = OBTM, 2 = BTM;  DESIGN ext47, ext, old2 or old4 (see s2common.h)
//
//   The proofs use  stage2z 2 ext47  (BTM, Computations 6.1 and 6.5 and Table 12 of the paper) and  stage2z 0 ext  (SSTM, Computation 8.2).
//   ext47 adds the four compounds (R L' and so on) to ext.  S2_ALLFB=1 makes all 70 F/B patterns start columns.
//   ext  allows all 43 moves that keep the F/B colours on the F/B spots, and tracks the FB pattern over all 70 patterns.
//   old2 reproduces stage2() of stages.cpp: same moves, same two goals, same layer sizes (checked against ../upper_stages.log).
//
// Environment: S2_THREADS, S2_CAP_GB (memory cap, at most 7), S2_DIR (temporary and result files), S2_SAVE="a b" (save the
//   reached sets of depths a..b for coverz.cpp), S2_BUF_GB (changed rows kept in RAM before spilling to disk, default 0.5),
//   S2_MAP=1 (keep the table in a file mapping instead of anonymous memory).
//
// Rows = classes of wing sets under the group A of order 32; columns = (C, FB, p).  R_d(row) = set of columns within distance d.
//       R_d(r)  =  R_{d-1}(r)  u  U_{cost 1} m^-1 R_{d-1}(m r)  u  U_{cost 2} m^-1 R_{d-2}(m r)
// Every layer is computed from the finished previous layers.  Changed rows go to a buffer and are copied only after all rows are done.
#include "s2common.h"
#include <sys/statvfs.h>
#include <array>

struct Bfs {
  Model& M; const size_t RB; u8 *R1 = 0, *R2 = 0; bool two; vector<u32> nb; int NM;
  vector<vector<u16>> cp; vector<int> lutId; vector<array<array<u64, 256>, 5>> lut;  // per (a, move)
  vector<u8> state1, state2;                                                         // per row: 0 empty, 1 partly, 2 full
  string dir;
  vector<u8> zero;
  u8* fileAlloc(size_t n) {  // shared mapping of a private file: the system can drop its pages instead of swapping other programs out
    CHECK(reserved + n + 300000000ull < MEM_CAP, "refusing to map %.2f GB on top of %.2f GB", n / 1e9, reserved / 1e9); struct statvfs v; CHECK(!statvfs(dir.c_str(), &v) && (double)v.f_bavail * v.f_frsize > 2.0 * n + 8e9, "not enough disk space");
    string fn = dir + "/table_" + to_string(getpid()) + ".bin"; int fd = open(fn.c_str(), O_CREAT | O_EXCL | O_RDWR, 0600); CHECK(fd >= 0, "cannot create %s", fn.c_str()); unlink(fn.c_str()); CHECK(!ftruncate(fd, n), "ftruncate");
    void* p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0); CHECK(p != MAP_FAILED, "mmap"); close(fd); reserved += n; return (u8*)p; }
  static size_t rowBytes(const Model& M) { return M.NF == 35 ? (size_t)M.NC * 9 : ((size_t)M.NC + 3) / 4; }
  Bfs(Model& m, bool alloc = true) : M(m), RB(rowBytes(m)) {
    NM = M.mv.size(); two = false; for (auto& x : M.mv) two |= x.cost == 2;
    dir = getenv("S2_DIR") ? getenv("S2_DIR") : string(getenv("TMPDIR") ? getenv("TMPDIR") : "/tmp") + "/stage2x";
    if (system(("mkdir -p '" + dir + "'").c_str())) die("cannot create %s", dir.c_str());
    printf("%s %s: %zu moves allowed, %d kept after removing duplicates; %u wing classes x %d x %d x 2 columns; %.0f states; bitmap %.2f GB%s; %d threads, cap %.1f GB\n",
           METN[M.met], DESN[M.des], M.all.size(), NM, M.NR, M.NC, M.NF, M.Nstates(), M.NR * RB / 1e9, two ? " x 2" : "", T, MEM_CAP / 1e9);
    if (alloc) { bool map = getenv("S2_MAP") && atoi(getenv("S2_MAP")); R1 = map ? fileAlloc(M.NR * RB + 16) : bigAlloc(M.NR * RB + 16); if (two) R2 = bigAlloc(M.NR * RB + 16); if (map) printf("the table is a %.2f GB file mapping in %s\n", M.NR * RB / 1e9, dir.c_str()); }
    zero.assign(RB + 16, 0);
    nb.resize((size_t)M.NR * NM); vector<MT> w; for (auto& x : M.mv) w.push_back(mk(MOVES[x.id].w));
    par(M.NR, [&](size_t a, size_t b, int) { for (size_t r = a; r < b; r++) for (int k = 0; k < NM; k++) nb[r * NM + k] = M.cls[M.rank(w[k](M.rep[r]))]; });
    // column maps: column q of row r has the neighbour a(m(q)) in row r'
    cp.resize(32 * NM); lutId.assign(32 * NM, -1); map<vector<u8>, int> seen;
    for (int a = 0; a < 32; a++) for (int k = 0; k < NM; k++) { auto& v = cp[a * NM + k]; v.resize(M.NC); for (int c = 0; c < M.NC; c++) v[c] = M.cA[a][M.cM[k][c]];
      if (M.NF == 35) { vector<u8> f(35), inv(35); for (int i = 0; i < 35; i++) f[i] = M.fA[a][M.fM[k][i]]; auto it = seen.find(f); if (it == seen.end()) { for (int i = 0; i < 35; i++) inv[f[i]] = i; array<array<u64, 256>, 5> L;
            for (int b = 0; b < 5; b++) for (int x = 0; x < 256; x++) { u64 o = 0; for (int j = 0; j < 8; j++) if ((x >> j & 1) && b * 8 + j < 35) o |= 1ull << inv[b * 8 + j]; L[b][x] = o; } it = seen.emplace(f, (int)lut.size()).first; lut.push_back(L); }
        lutId[a * NM + k] = it->second; } }
    state1.assign(M.NR, 0); state2.assign(M.NR, 0);
  }
  // bit of column (c, f, p) in a row
  bool get(const u8* row, int c, int f, int p) const { size_t b = M.NF == 35 ? (size_t)c * 72 + p * 35 + f : (size_t)c * 2 + p; return row[b >> 3] >> (b & 7) & 1; }
  void set(u8* row, int c, int f, int p) const { size_t b = M.NF == 35 ? (size_t)c * 72 + p * 35 + f : (size_t)c * 2 + p; row[b >> 3] |= 1 << (b & 7); }
  static const u64 M35 = (1ull << 35) - 1;
  static void unit72(const u8* p, u64& u0, u64& u1) { u64 lo; memcpy(&lo, p, 8); u0 = lo & M35; u1 = (lo >> 35 | (u64)p[8] << 29) & M35; }
  // new row = old row u pulls; returns its number of columns
  struct Scratch { vector<u64> d0, d1; vector<u8> a0, a1; };
  u32 pull(size_t r, u8* out, Scratch& s) const {
    const u32* e = &nb[r * NM]; u32 cnt = 0;
    if (M.NF == 35) {
      s.d0.assign(M.NC, 0); s.d1.assign(M.NC, 0);
      for (int k = 0; k < NM; k++) { size_t r2 = e[k] >> 5; int a = e[k] & 31; if (!state1[r2]) continue; const u8* src = R1 + r2 * RB; const u16* c2 = cp[a * NM + k].data(); auto& L = lut[lutId[a * NM + k]];
        u64 *x = s.d0.data(), *y = s.d1.data(); if (M.mv[k].pf) swap(x, y);
        for (int c = 0; c < M.NC; c++) { u64 u0, u1; unit72(src + 9 * (size_t)c2[c], u0, u1);
          x[c] |= L[0][u0 & 255] | L[1][u0 >> 8 & 255] | L[2][u0 >> 16 & 255] | L[3][u0 >> 24 & 255] | L[4][u0 >> 32];
          y[c] |= L[0][u1 & 255] | L[1][u1 >> 8 & 255] | L[2][u1 >> 16 & 255] | L[3][u1 >> 24 & 255] | L[4][u1 >> 32]; } }
      const u8* old = state1[r] ? R1 + r * RB : zero.data();
      for (int c = 0; c < M.NC; c++) { u64 u0, u1; unit72(old + 9 * (size_t)c, u0, u1); u0 |= s.d0[c]; u1 |= s.d1[c]; cnt += __builtin_popcountll(u0) + __builtin_popcountll(u1); u64 lo = u0 | u1 << 35; memcpy(out + 9 * (size_t)c, &lo, 8); out[9 * (size_t)c + 8] = u1 >> 29; }
    } else {
      s.a0.assign(M.NC + 8, 0); s.a1.assign(M.NC + 8, 0);
      for (int k = 0; k < NM; k++) { size_t r2 = e[k] >> 5; int a = e[k] & 31; bool c1 = M.mv[k].cost == 1; if (!(c1 ? state1 : state2)[r2]) continue; const u8* src = (c1 ? R1 : R2) + r2 * RB; const u16* c2 = cp[a * NM + k].data();
        u8* x = (M.mv[k].pf ? s.a1 : s.a0).data(); for (int c = 0; c < M.NC; c++) { u32 q = c2[c]; x[c] |= src[q >> 2] >> ((q & 3) * 2); } }
      memcpy(out, R1 + r * RB, RB);
      for (int c = 0; c < M.NC; c++) { u32 u = s.a0[c] & 3, v = s.a1[c] & 3; u |= v >> 1 | (v & 1) << 1; out[c >> 2] |= u << ((c & 3) * 2); }
      for (size_t i = 0; i < RB; i++) cnt += __builtin_popcount(out[i]);
    }
    return cnt;
  }
  u32 full() const { return (u32)M.NC * M.NF * 2; }
  void addGoals() {
    for (auto& g : M.goals()) { u32 r = M.cls[M.rank(g.S)] >> 5; int hit = 0;
      for (int a = 0; a < 32; a++) if (M.actS(a, g.S) == M.rep[r]) { hit++; for (int f : M.f12) set(R1 + r * RB, M.cA[a][M.cidx(g.C)], M.fA[a][f], 0); } CHECK(hit == M.stabOf(r), "goal row"); state1[r] = 1; }
  }
  // number of unreached wing sets for every column whose FB class lies in the 12-orbit, as in stages.cpp
  vector<double> unreached(int nf, const vector<int>& fl) const {
    size_t Q = (size_t)M.NC * nf * 2; vector<vector<u64>> z(T, vector<u64>(Q, 0)); atomic<u64> empty(0);
    par(M.NR, [&](size_t a, size_t b, int t) { for (size_t r = a; r < b; r++) { if (state1[r] == 2) continue; u32 w = M.orb[r]; if (!state1[r]) { empty += w; continue; } const u8* row = R1 + r * RB; u64* o = z[t].data();
        if (M.NF == 1) { for (int c = 0; c < M.NC; c++) { u32 u = row[c >> 2] >> ((c & 3) * 2); o[c * 2] += w * (~u & 1); o[c * 2 + 1] += w * (~u >> 1 & 1); } }
        else for (int c = 0; c < M.NC; c++) { u64 u0, u1; unit72(row + 9 * (size_t)c, u0, u1); u64* q = o + (size_t)c * nf * 2; for (int i = 0; i < nf; i++) { q[2 * i] += w * (~u0 >> fl[i] & 1); q[2 * i + 1] += w * (~u1 >> fl[i] & 1); } } } });
    for (int t = 1; t < T; t++) for (size_t q = 0; q < Q; q++) z[0][q] += z[t][q];
    vector<int> pos(M.NF, -1); for (int i = 0; i < nf; i++) pos[fl[i]] = i; vector<double> res(Q, 0);
    for (int c = 0; c < M.NC; c++) for (int i = 0; i < nf; i++) for (int p = 0; p < 2; p++) { double v = 0; for (int a = 0; a < 32; a++) v += z[0][((size_t)M.cA[a][c] * nf + pos[M.fA[a][fl[i]]]) * 2 + p]; res[((size_t)c * nf + i) * 2 + p] = v / 32 + (double)empty; }
    return res;
  }
  void save(int d) {  // the columns with FB in the 12-orbit; bit ((c*nf + i)*2 + p) of each row
    vector<int> fl = M.startFB(); int nf = fl.size(); size_t B = ((size_t)M.NC * nf * 2 + 7) / 8; string fn = dir + "/R_" + METN[M.met] + "_" + M.tag() + "_" + to_string(d) + ".bin", tmp = fn + ".tmp";
    int fd = open(tmp.c_str(), O_CREAT | O_TRUNC | O_WRONLY, 0644); CHECK(fd >= 0, "cannot write %s", tmp.c_str());
    par(M.NR, [&](size_t a, size_t b, int) { vector<u8> buf(B * (b - a), 0); for (size_t r = a; r < b; r++) { u8* o = &buf[(r - a) * B]; const u8* row = R1 + r * RB; if (nf == 1) { memcpy(o, row, B); continue; } size_t k = 0;
          for (int c = 0; c < M.NC; c++) { u64 u0, u1; unit72(row + 9 * (size_t)c, u0, u1); for (int i = 0; i < nf; i++, k += 2) o[k >> 3] |= ((u0 >> fl[i] & 1) | (u1 >> fl[i] & 1) << 1) << (k & 7); } }
        CHECK(pwrite(fd, buf.data(), buf.size(), a * B) == (ssize_t)buf.size(), "write failed"); }, 64);
    close(fd); CHECK(!rename(tmp.c_str(), fn.c_str()), "rename"); printf("   saved %s (%.2f GB)\n", fn.c_str(), B * M.NR / 1e9);
  }
  void run(int maxd) {
    addGoals(); int s0 = 99, s1 = -1; if (getenv("S2_SAVE")) sscanf(getenv("S2_SAVE"), "%d %d", &s0, &s1);
    const u64 BUF = (u64)((getenv("S2_BUF_GB") ? atof(getenv("S2_BUF_GB")) : 0.5) * 1e9); CHECK(reserved + BUF < MEM_CAP, "row buffer does not fit"); reserved += BUF;
    vector<u32> cnt(M.NR, 0); for (u32 r = 0; r < M.NR; r++) for (size_t i = 0; i < RB && state1[r]; i++) cnt[r] += __builtin_popcount(R1[r * RB + i]);
    const int nf = M.f12.size(); double cum = 0; int last = 0, quiet = 0; int lastStart = 0;
    auto states = [&](const vector<u32>& c) { u64 s = 0; for (u32 r = 0; r < M.NR; r++) s += (u64)M.orb[r] * c[r]; return (double)s * M.mult(); };
    double prevStart = 0, startTot = 2704156.0 * 12870 * 2 * (M.NF == 35 ? 12 : 1);
    auto report = [&](int d) { double c = states(cnt), fresh = c - cum; cum = c; if (fresh > 0) { last = d; quiet = 0; } else quiet++;
      auto u = unreached(nf, M.f12); double mx = 0, tot = 0, mn = 1e18; for (double v : u) { mx = max(mx, v); mn = min(mn, v); tot += v; }
      double sr = startTot - tot * (M.NF == 35 ? 2 : 1) * (M.des == OLD2 ? 1 : 2); if (sr > prevStart) lastStart = d; CHECK(M.NF == 35 || sr == cum, "the two ways of counting states disagree: %.0f, %.0f", sr, cum);
      printf("depth %2d: %15.0f new, %15.0f in all (%.6f%%) | start states: %15.0f new, %11.6f%% | worst start column: %.0f unreached wing sets%s, best %.0f | %.0f s, %.2f GB\n",
             d, fresh, cum, 100 * cum / M.Nstates(), sr - prevStart, 100 * sr / startTot, mx, mx < 2048 ? " (< 2048)" : "", mn, el(), peakMem / 1e9); prevStart = sr; fflush(stdout);
      if (ALLFB && M.NF == 35) { vector<int> fl = M.startFB(); auto ua = unreached(35, fl); double ma = 0, mi = 1e18; for (double v : ua) { ma = max(ma, v); mi = min(mi, v); }
        printf("          all 70 F/B patterns: worst column %.0f unreached wing sets%s, best %.0f\n", ma, ma < 2048 ? " (< 2048)" : "", mi); fflush(stdout); }
      if (d >= s0 && d <= s1) save(d); };
    report(0);
    for (int d = 1; d <= maxd && quiet < (two ? 2 : 1) && cum < M.Nstates(); d++) {
      vector<Scratch> sc(T); mutex mu; vector<pair<u32, u8*>> kept; vector<u32> spilled; atomic<u64> used(0); vector<u32> c2(cnt); string fn = dir + "/spill_" + to_string(getpid()) + ".bin"; int fd = -1; atomic<u64> slot(0); vector<vector<pair<u32, u64>>> where(T);
      par(M.NR, [&](size_t a, size_t b, int t) { static thread_local vector<u8> out; out.assign(RB + 16, 0); for (size_t r = a; r < b; r++) { if (cnt[r] == full()) continue; u32 n = pull(r, out.data(), sc[t]); if (n == cnt[r]) continue; CHECK(n > cnt[r], "row shrank"); c2[r] = n;
            if ((used += RB) <= BUF) { u8* p = (u8*)malloc(RB); CHECK(p, "malloc"); memcpy(p, out.data(), RB); lock_guard<mutex> g(mu); kept.push_back({(u32)r, p}); }
            else { { lock_guard<mutex> g(mu); if (fd < 0) { fd = open(fn.c_str(), O_CREAT | O_EXCL | O_RDWR, 0600); CHECK(fd >= 0, "cannot create %s", fn.c_str()); unlink(fn.c_str()); /* private: no other process can open it */ } } u64 s = slot++; CHECK(pwrite(fd, out.data(), RB, s * RB) == (ssize_t)RB, "spill failed (disk full?)"); where[t].push_back({(u32)r, s}); } } }, 16);
      if (two) { memcpy(R2, R1, M.NR * RB); state2 = state1; }
      for (auto& k : kept) { memcpy(R1 + (size_t)k.first * RB, k.second, RB); free(k.second); }
      vector<pair<u32, u64>> wh; for (auto& v : where) wh.insert(wh.end(), v.begin(), v.end());
      par(wh.size(), [&](size_t a, size_t b, int) { for (size_t i = a; i < b; i++) CHECK(pread(fd, R1 + (size_t)wh[i].first * RB, RB, wh[i].second * RB) == (ssize_t)RB, "reading the spill file"); }, 16);
      if (fd >= 0) close(fd);
      cnt.swap(c2); for (u32 r = 0; r < M.NR; r++) state1[r] = cnt[r] == 0 ? 0 : cnt[r] == full() ? 2 : 1;
      report(d);
    }
    printf("RESULT %s %s: %.0f of %.0f states reached%s; max depth %d, over the start states %d; peak memory %.2f GB, %.0f s\n", METN[M.met], DESN[M.des], cum, M.Nstates(), cum == M.Nstates() ? " (all)" : "", last, lastStart, peakMem / 1e9, el());
  }
};

int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0); if (ac < 3) { printf("usage: %s METRIC(0 SSTM, 1 OBTM, 2 BTM) DESIGN(old2, old4, ext) [MAXDEPTH]\n", av[0]); return 2; }
  int met = atoi(av[1]); CHECK(met >= 0 && met <= 2, "metric"); int des = -1; for (int i = 0; i < 4; i++) if (!strcmp(av[2], DESN[i])) des = i; CHECK(des >= 0, "design");
  startWatchdog(); Model M(met, (Design)des); Bfs B(M); B.run(ac > 3 ? atoi(av[3]) : 99);
}
