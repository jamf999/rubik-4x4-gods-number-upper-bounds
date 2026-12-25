// layers.cpp -- exact breadth-first search of stage 2, own program.
//   layers METRIC SET DIR [cols=D,D..] [all=D,D..] [tail=D,D..] [stop=D]
//     SET 43: block turns that keep pair A on the F/B spots.   SET 47: also the four inner double-slice quarter turns that carry A to another
//             axis, each followed by a rotation of the whole cube that brings A back (cost = cost of the block turn alone).
//     cols=D  start columns with the F/B pattern in P12 at depth D;  all=D  columns of all 70 patterns;  tail=D  list of the entries beyond D
// State (S, C, F, p): places S of the low-labelled wings (24 choose 12), places C of the colours of pair B on the 16 other spots (16 choose 8),
// places F of one colour of pair A on the F/B spots (8 choose 4), wing parity p: 4,872,348,280,800 states.  Goals: S in {LOW, HIGH},
// C in {UD, RL}, F in P12, p = 0.
// Symmetry used: the 16 cube symmetries that keep the F/B axis (checked below: each maps every turn of the set to a turn of the set with the
// same cost and parity, and the goals to the goals), and complementing S, C or F (moves are permutations of places, the goal set is closed).
// Row = class of S under 16 symmetries x complement; cell = C up to complement; 70 bits = (F up to complement) + 35 p.
// Layer d+1 is pulled from the finished layer d, which is a read-only file mapping, into a new file.
#include "com.h"
#include <array>
#include <fcntl.h>
#include <map>
#include <sys/mman.h>
#include <sys/statvfs.h>
using namespace std;
static const int NC = 6435, NF = 35; static const size_t RB = 57920; static const u64 M35 = (1ull << 35) - 1; static const double FULL = 4872348280800.0, STARTS = 835259705280.0;
struct Move { int cost, odd; string name; u8 w[24], x[24]; Pos W, X; };
int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0); memCap(3.0); NEED(ac >= 4, "usage: layers METRIC 43|47 DIR [cols=..] [all=..] [tail=..] [stop=..]"); int met = atoi(av[1]), set = atoi(av[2]); string dir = av[3]; vector<int> cols, allc, tail; int stop = 99;
  for (int i = 4; i < ac; i++) { string a = av[i]; auto lst = [&](vector<int>& v) { for (char* q = strtok(strchr(av[i], '=') + 1, ","); q; q = strtok(0, ",")) v.push_back(atoi(q)); }; if (a.rfind("cols=", 0) == 0) lst(cols); else if (a.rfind("all=", 0) == 0) lst(allc); else if (a.rfind("tail=", 0) == 0) lst(tail); else if (a.rfind("stop=", 0) == 0) stop = atoi(a.c_str() + 5); else fail("argument %s", av[i]); }
  auto has = [](const vector<int>& v, int d) { return count(v.begin(), v.end(), d) > 0; };
  // ---------- symmetries and moves
  vector<int> g16; for (int s = 0; s < 48; s++) if (Pos(SYMM[s].x)(M_FB) == M_FB) g16.push_back(s); NEED(g16.size() == 16, "symmetries"); vector<Pos> gw, gx; for (int s : g16) { gw.emplace_back(SYMM[s].w); gx.emplace_back(SYMM[s].x); }
  vector<Move> full; for (auto& t : TURN) { Pos X(t.x); u32 im = X(M_FB); Move m; m.cost = t.cost[met]; m.odd = t.odd; m.name = t.name; memcpy(m.w, t.w, 24); memcpy(m.x, t.x, 24);
    if (im == M_UD || im == M_RL) { if (set == 43) continue; int r = -1; for (int s = 0; s < 48 && r < 0; s++) if (SYMM[s].det == 1 && Pos(SYMM[s].x)(im) == M_FB) r = s; for (int k = 0; k < 24; k++) { m.w[k] = SYMM[r].w[m.w[k]]; m.x[k] = SYMM[r].x[m.x[k]]; } m.name += "+regrip"; } else if (im != M_FB) continue;
    int sg = 0; for (int a = 0; a < 24; a++) for (int b = a + 1; b < 24; b++) sg ^= m.w[a] > m.w[b]; NEED(sg == m.odd, "parity of %s", t.name); m.W = Pos(m.w); m.X = Pos(m.x); NEED(m.X(M_FB) == M_FB, "F/B"); full.push_back(m); }
  NEED((int)full.size() == set, "%zu moves", full.size());
  auto eqUpTo = [&](const u8* w1, const u8* x1, const Move& b) { for (int s : g16) { bool e = true; for (int k = 0; k < 24 && e; k++) e = SYMM[s].w[w1[k]] == b.w[k] && SYMM[s].x[x1[k]] == b.x[k]; if (e) return true; } return false; };   // b = symmetry after a ?
  for (int s : g16) { Pos W(SYMM[s].w), X(SYMM[s].x); u32 a = W(M_LOW), b = X(M_UD); NEED((a == M_LOW || a == (ALL24 ^ M_LOW)) && (b == M_UD || b == M_RL), "goal set"); for (u32 p : M_P12) NEED(count(M_P12, M_P12 + 12, X(p)) && count(M_P12, M_P12 + 12, M_FB ^ p), "P12");
    for (auto& m : full) { u8 w[24], x[24]; for (int k = 0; k < 24; k++) { w[SYMM[s].w[k]] = SYMM[s].w[m.w[k]]; x[SYMM[s].x[k]] = SYMM[s].x[m.x[k]]; } bool f = false; for (auto& n : full) f |= n.cost == m.cost && n.odd == m.odd && eqUpTo(w, x, n); NEED(f, "symmetry %d does not keep the move set (%s)", s, m.name.c_str()); } }
  vector<Move> mv; int c2 = 0; for (auto& m : full) if (m.cost == 1) { bool dup = false; for (auto& k : mv) dup |= eqUpTo(m.w, m.x, k); if (!dup) mv.push_back(m); }
  for (auto& m : full) if (m.cost == 2) { bool f = false; for (auto& a : full) for (auto& b : full) if (!f && a.cost == 1 && b.cost == 1) { u8 w[24], x[24]; for (int k = 0; k < 24; k++) { w[k] = b.w[a.w[k]]; x[k] = b.x[a.x[k]]; } f = eqUpTo(w, x, m); } NEED(f, "%s is not two moves of cost 1", m.name.c_str()); c2++; }
  const int K = mv.size(); printf("%s set %d: %zu moves, %d of cost 2 (each two of cost 1 up to a symmetry), %d of cost 1 left after dropping copies up to a symmetry:", METRIC[met], set, full.size(), c2, K); for (auto& m : mv) printf(" %s", m.name.c_str()); puts("");
  // ---------- rows
  vector<u32> sets; vector<u32> rk(1 << 24, ~0u); for (u32 s = 0; s < 1u << 24; s++) if (pop(s) == 12) { rk[s] = sets.size(); sets.push_back(s); } NEED(sets.size() == 2704156, "C(24,12)");
  vector<u32> rowOf(sets.size(), ~0u), rep; vector<u8> via(sets.size()); vector<int> orb;
  for (u32 i = 0; i < sets.size(); i++) if (rowOf[i] == ~0u) { int n = 0; for (int g = 0; g < 16; g++) { u32 t = gw[g](sets[i]); for (u32 u : {t, ALL24 ^ t}) if (rowOf[rk[u]] == ~0u) { rowOf[rk[u]] = rep.size(); n++; } } rep.push_back(sets[i]); orb.push_back(n); }
  const size_t NR = rep.size(); NEED(NR == 86048, "%zu rows", NR);
  parfor(sets.size(), 4096, [&](size_t i, int) { u32 r = rep[rowOf[i]]; int f = -1; for (int g = 0; g < 16 && f < 0; g++) { u32 t = gw[g](sets[i]); if (t == r || t == (ALL24 ^ r)) f = g; } NEED(f >= 0, "row symmetry"); via[i] = f; });
  // ---------- cells and pattern bits
  const u32 SP = M_UD | M_RL; vector<int> ci(65536, -1), fi(256, -1); vector<u32> cm, fm; for (int v = 0; v < 65536; v++) if (pop(v) == 8 && ci[v] < 0) { ci[v] = ci[v ^ 65535] = cm.size(); cm.push_back(spread(v, SP)); } for (int v = 0; v < 256; v++) if (pop(v) == 4 && fi[v] < 0) { fi[v] = fi[v ^ 255] = fm.size(); fm.push_back(spread(v, M_FB)); }
  NEED(cm.size() == NC && fm.size() == NF, "centre classes"); auto cx = [&](u32 m) { return ci[pack(m, SP)]; }; auto fx = [&](u32 m) { return fi[pack(m, M_FB)]; };
  vector<int> f12; for (u32 p : M_P12) if (!count(f12.begin(), f12.end(), fx(p))) f12.push_back(fx(p)); sort(f12.begin(), f12.end()); NEED(f12.size() == 6, "P12"); u64 m12 = 0; for (int f : f12) m12 |= 1ull << f;
  // ---------- tables: row and symmetry after a move; cell map; pattern-bit map (pull: new bit f = old bit perm[f])
  vector<u32> nb(NR * K); parfor(NR, 256, [&](size_t r, int) { for (int k = 0; k < K; k++) { u32 i = rk[mv[k].W(rep[r])]; nb[r * K + k] = rowOf[i] << 4 | via[i]; } });
  vector<u16> ct((size_t)K * 16 * NC); vector<int> fid(K * 16); typedef array<array<u64, 128>, 5> FT; vector<FT> ft; { map<vector<int>, int> seen; for (int k = 0; k < K; k++) for (int g = 0; g < 16; g++) { for (int c = 0; c < NC; c++) { int t = cx(gx[g](mv[k].X(cm[c]))); NEED(t >= 0, "cell map"); ct[(size_t)(k * 16 + g) * NC + c] = t; }
        vector<int> p; for (int f = 0; f < NF; f++) p.push_back(fx(gx[g](mv[k].X(fm[f])))); auto it = seen.find(p); if (it == seen.end()) { it = seen.emplace(p, ft.size()).first; ft.emplace_back(); for (int q = 0; q < 5; q++) for (int v = 0; v < 128; v++) { u64 o = 0; for (int f = 0; f < NF; f++) if (p[f] / 7 == q && v >> p[f] % 7 & 1) o |= 1ull << f; ft.back()[q][v] = o; } } fid[k * 16 + g] = it->second; } }
  printf("%zu rows x %zu bytes = %.2f GB a layer, %d threads, tables %.0f s\n", NR, RB, NR * RB / 1e9, THREADS, secs());
  // ---------- layer files
  auto get = [](const u8* row, int c, u64& a, u64& b) { u64 v; memcpy(&v, row + 9 * c, 8); a = v & M35; b = v >> 35 | (u64)row[9 * c + 8] << 29; };
  auto put = [](u8* row, int c, u64 a, u64 b) { u64 v = a | b << 35; memcpy(row + 9 * c, &v, 8); row[9 * c + 8] = b >> 29; };
  auto space = [&](double need) { struct statvfs s; NEED(!statvfs(dir.c_str(), &s), "no folder %s", dir.c_str()); double f = (double)s.f_bavail * s.f_frsize; NEED(f > need + 3e9, "only %.1f GB of disk free", f / 1e9); };
  auto fname = [&](int d) { return dir + "/lay_" + METRIC[met] + to_string(set) + "_" + to_string(d) + ".tmp"; };
  auto wr = [&](int fd, const void* b, size_t n, size_t o) { auto p = (const char*)b; while (n) { ssize_t k = pwrite(fd, p, n, o); NEED(k > 0, "disk write"); p += k; o += k; n -= k; } };
  auto create = [&](const string& n, size_t bytes) { int fd = open(n.c_str(), O_RDWR | O_CREAT | O_TRUNC, 0644); NEED(fd >= 0, "cannot write %s", n.c_str()); NEED(!ftruncate(fd, bytes), "size"); fcntl(fd, F_NOCACHE, 1); return fd; };
  auto view = [&](int fd) { void* p = mmap(0, NR * RB, PROT_READ, MAP_SHARED, fd, 0); NEED(p != MAP_FAILED, "mmap"); return (const u8*)p; };
  vector<u32> cnt(NR, 0), cn2(NR, 0), sc(NR, 0), sc2(NR, 0); auto sum = [&](const vector<u32>& v) { double s = 0; for (size_t r = 0; r < NR; r++) s += 4.0 * v[r] * orb[r]; return s; };
  space(2.0 * NR * RB); int fd = create(fname(0), NR * RB); { vector<u8> b(RB, 0); put(b.data(), cx(M_UD), m12, 0); size_t r = rowOf[rk[M_LOW]]; wr(fd, b.data(), RB, r * RB); cnt[r] = sc[r] = 6; }
  const u8* V = view(fd); double tot = sum(cnt), stot = sum(sc); printf("depth 0: %.0f | start %.0f\n", tot, stot); const int BLK = 256; vector<vector<u8>> buf(THREADS, vector<u8>(BLK * RB));
  // ---------- output: columns for labels.cpp, bit r of word block [c][f][p]
  auto saveCols = [&](int d, const vector<int>& fl, const char* tag) { const size_t W = (NR + 63) / 64, per = fl.size() * 2 * W; string n = dir + "/col_" + METRIC[met] + to_string(set) + "_" + tag + "_" + to_string(d) + ".bin"; space(NC * per * 8.0); int f = create(n, NC * per * 8); int step = max<int>(1, 900000000 / (per * 8)); double t0 = secs(); vector<u64> A((size_t)step * per);
    for (int c0 = 0; c0 < NC; c0 += step) { int c1 = min(NC, c0 + step); parfor(W, 2, [&](size_t w, int) { size_t r0 = w * 64, r1 = min(NR, r0 + 64); vector<u64> lo(64), hi(64);
          for (int c = c0; c < c1; c++) { fill(lo.begin(), lo.end(), 0); fill(hi.begin(), hi.end(), 0); u64 any = 0; for (size_t r = r0; r < r1; r++) { get(V + r * RB, c, lo[r - r0], hi[r - r0]); any |= lo[r - r0] | hi[r - r0]; }
            for (u64* z : {lo.data(), hi.data()}) { if (!any) break; u64 m = 0x00000000ffffffffull; for (int j = 32; j; j >>= 1, m ^= m << j) for (int k = 0; k < 64; k = (k + j + 1) & ~j) { u64 t = (z[k] >> j ^ z[k + j]) & m; z[k] ^= t << j; z[k + j] ^= t; } }   // bit f of word r <-> bit r of word f
            for (size_t i = 0; i < fl.size(); i++) { A[(c - c0) * per + (2 * i) * W + w] = lo[fl[i]]; A[(c - c0) * per + (2 * i + 1) * W + w] = hi[fl[i]]; } } });
      wr(f, A.data(), (c1 - c0) * per * 8, c0 * per * 8); }
    close(f); printf("   wrote %s, %.2f GB, %.0f s\n", n.c_str(), NC * per * 8 / 1e9, secs() - t0); };
  auto saveTail = [&](int d) { string n = dir + "/tail_" + METRIC[met] + to_string(set) + "_" + to_string(d) + ".txt"; FILE* f = fopen(n.c_str(), "w"); NEED(f, "tail"); long k = 0; for (size_t r = 0; r < NR; r++) if (cnt[r] < NC * 70u) for (int c = 0; c < NC; c++) { u64 a, b; get(V + r * RB, c, a, b); for (int q = 0; q < 2; q++) for (u64 z = ~(q ? b : a) & M35; z; z &= z - 1) { fprintf(f, "%u %u %u %d\n", rep[r], cm[c], fm[__builtin_ctzll(z)], q); k++; } } fclose(f); printf("   wrote %s, %ld entries beyond %d\n", n.c_str(), k, d); };
  vector<int> all35; for (int f = 0; f < NF; f++) all35.push_back(f);
  auto save = [&](int d) { if (has(cols, d)) saveCols(d, f12, "p12"); if (has(allc, d)) saveCols(d, all35, "all"); if (has(tail, d)) saveTail(d); };
  save(0);
  for (int d = 1; tot < FULL && d <= stop; d++) { double t0 = secs(); space(NR * RB); int nf = create(fname(d), NR * RB); { atomic<u64> sink(0); parfor(NR * RB >> 20, 4, [&](size_t i, int) { u64 s = 0; for (size_t q = 0; q < 1 << 20; q += 16384) s += V[(i << 20) + q]; sink += s; }); }
    parfor((NR + BLK - 1) / BLK, 1, [&](size_t bl, int t) { size_t r0 = bl * BLK, r1 = min(NR, r0 + BLK); u8* B = buf[t].data(); bool any = false; static thread_local u64 o0[NC], o1[NC]; static thread_local int live[NC];
      for (size_t r = r0; r < r1; r++) { int nl = 0; const u8* own = V + r * RB; for (int c = 0; c < NC; c++) { get(own, c, o0[c], o1[c]); live[nl] = c; nl += o0[c] != M35 || o1[c] != M35; }
        for (int k = 0; k < K && nl; k++) { u32 q = nb[r * K + k]; size_t r2 = q >> 4; if (!cnt[r2]) continue; int g = q & 15; const u8* src = V + r2 * RB; const u16* cp = &ct[(size_t)(k * 16 + g) * NC]; const FT& T = ft[fid[k * 16 + g]]; const bool odd = mv[k].odd; int n = 0;
          for (int i = 0; i < nl; i++) { int c = live[i]; u64 a, b; get(src, cp[c], a, b); if (a | b) { if (odd) swap(a, b); o0[c] |= T[0][a & 127] | T[1][a >> 7 & 127] | T[2][a >> 14 & 127] | T[3][a >> 21 & 127] | T[4][a >> 28]; o1[c] |= T[0][b & 127] | T[1][b >> 7 & 127] | T[2][b >> 14 & 127] | T[3][b >> 21 & 127] | T[4][b >> 28]; }
            live[n] = c; n += o0[c] != M35 || o1[c] != M35; } nl = n; }
        u8* out = B + (r - r0) * RB; memset(out + 9 * NC, 0, RB - 9 * NC); u32 n = 0, s = 0; for (int c = 0; c < NC; c++) { put(out, c, o0[c], o1[c]); n += __builtin_popcountll(o0[c]) + __builtin_popcountll(o1[c]); s += __builtin_popcountll(o0[c] & m12) + __builtin_popcountll(o1[c] & m12); } cn2[r] = n; sc2[r] = s; any |= n > 0; }
      if (any) wr(nf, B, (r1 - r0) * RB, r0 * RB); });
    munmap((void*)V, NR * RB); close(fd); unlink(fname(d - 1).c_str()); fd = nf; V = view(fd); swap(cnt, cn2); swap(sc, sc2); double a = sum(cnt), s = sum(sc);
    printf("depth %d: %.0f | within %.0f (%.6f%%) | start states %.0f, within %.6f%% | %.1f s, total %.0f s, peak %.2f GB\n", d, a - tot, a, 100 * a / FULL, s - stot, 100 * s / STARTS, secs() - t0, secs(), memPeak / 1e9); tot = a; stot = s; save(d); }
  munmap((void*)V, NR * RB); close(fd); for (int d = 0; d < 40; d++) unlink(fname(d).c_str());
  printf("END %s set %d: %.0f of %.0f states%s, %.0f s, peak %.2f GB\n", METRIC[met], set, tot, FULL, tot == FULL ? " (all)" : "", secs(), memPeak / 1e9);
}
