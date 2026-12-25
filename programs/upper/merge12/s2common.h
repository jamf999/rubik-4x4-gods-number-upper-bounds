// s2common.h -- geometry, symmetry and state coordinates of stage 2 of the staged 4x4x4 solver.
// Used by stage2z.cpp (breadth-first searches) and coverz.cpp (exact use of the 2,048 wing labellings).
// Designs (sets of moves): ext47 = 43 moves + four compounds of cost 1 in BTM, 2 in OBTM/SSTM; ext = the 43 moves; old2, old4 = earlier ones.
// The proofs use ext47 in BTM (the 47 turns T47 of the paper) and ext in SSTM (its moves of cost 1 are the 28 turns T28).
// S2_ALLFB=1: all 70 F/B patterns are start columns (the search for good columns); without it only the 12 patterns of the paper.
//
// STATE of stage 2:  (S, C, FB, p)
//   S   positions of the 12 wings that are called "low"            C(24,12) = 2,704,156
//   C   positions of the UD-coloured centres on the 16 U/D/R/L spots  C(16,8) = 12,870
//   FB  positions of colour B on the 8 F/B spots                        C(8,4) = 70   (12 of them are allowed at start and goal)
//   p   parity of the wing permutation                                            2
// GOALS: S in {LOW, HIGH}, C in {UD spots, RL spots}, FB in the 12-orbit, p = 0.
//   stages.cpp uses the two goals (LOW,UD), (HIGH,RL).  The other two are equally good: S = HIGH becomes S = LOW when all
//   twelve pairs swap their labels, which is one of the 2,048 legal relabellings (12 is even); (LOW,RL) is (HIGH,UD) after
//   a quarter turn of the whole cube about the F axis.  With all four goals, S and its complement (and C and its
//   complement, and FB and its complement) are always equally far, so each of the three is stored up to complement.
// SYMMETRY: the 16 cube symmetries that keep the F/B axis, times complementing S: a group A of order 32.
#pragma once
#include "../up4.h"
#include <mach/mach.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <unistd.h>
#include <fcntl.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdarg>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;

//====================================================================================================== utilities
static int T = getenv("S2_THREADS") ? atoi(getenv("S2_THREADS")) : 10;
static const u64 MEM_CAP = (u64)((getenv("S2_CAP_GB") ? min(7.0, atof(getenv("S2_CAP_GB"))) : 7.0) * 1e9);  // never above 7 GB
static const chrono::steady_clock::time_point T0 = chrono::steady_clock::now();
static double el() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); }
[[noreturn]] static void die(const char* f, ...) {
  va_list a; va_start(a, f); fflush(stdout); printf("\nFATAL: "); vprintf(f, a); printf("\n"); fflush(stdout); va_end(a); _exit(1);
}
#define CHECK(x, ...) do { if (!(x)) die(__VA_ARGS__); } while (0)
static u64 footprint() {
  task_vm_info_data_t v; mach_msg_type_number_t n = TASK_VM_INFO_COUNT;
  return task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&v, &n) == KERN_SUCCESS ? v.phys_footprint : 0;
}
static atomic<u64> peakMem(0);
static void startWatchdog() {
  thread([] { for (;;) { u64 f = footprint(); if (f > peakMem) peakMem = f; if (f > MEM_CAP) die("memory footprint %.2f GB exceeds the cap of %.2f GB", f / 1e9, MEM_CAP / 1e9); this_thread::sleep_for(chrono::milliseconds(100)); } }).detach();
}
static u64 reserved = 0;  // sum of all big allocations, whether touched yet or not
static u8* bigAlloc(size_t n) {
  CHECK(reserved + n + 300000000ull < MEM_CAP, "refusing to allocate %.2f GB on top of %.2f GB (cap %.2f GB)", n / 1e9, reserved / 1e9, MEM_CAP / 1e9);
  void* p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0); CHECK(p != MAP_FAILED, "mmap failed"); reserved += n; return (u8*)p;
}
template <class F> static void par(size_t N, F f, size_t chunk = 0) {  // f(begin, end, thread)
  atomic<size_t> nx(0); size_t ch = chunk ? chunk : max<size_t>(1, N / 800); vector<thread> th;
  for (int t = 0; t < T; t++) th.emplace_back([&, t] { for (;;) { size_t a = nx.fetch_add(ch); if (a >= N) return; f(a, min(N, a + ch), t); } });
  for (auto& t : th) t.join();
}

//====================================================================================================== geometry
struct MT { u32 t[3][256]; u32 operator()(u32 s) const { return t[0][s & 255] | t[1][s >> 8 & 255] | t[2][s >> 16 & 255]; } };
static MT mk(const u8* d) { MT r; for (int b = 0; b < 3; b++) for (int v = 0; v < 256; v++) { u32 o = 0; for (int k = 0; k < 8; k++) if (v >> k & 1) o |= 1u << d[b * 8 + k]; r.t[b][v] = o; } return r; }
static u32 maskof(const u8* a, function<bool(int)> f) { u32 r = 0; for (int i = 0; i < 24; i++) if (f(a[i])) r |= 1u << i; return r; }
static u32 pextS(u32 v, u32 m) { u32 r = 0; int k = 0; for (; m; m &= m - 1, k++) if (v & (m & -m)) r |= 1u << k; return r; }
static u32 pdepS(u32 v, u32 m) { u32 r = 0; for (; m; m &= m - 1, v >>= 1) if (v & 1) r |= m & -m; return r; }
static int sgnp(const u8* p) { bool v[24] = {}; int s = 0; for (int i = 0; i < 24; i++) { int l = 0, j = i; while (!v[j]) { v[j] = 1; j = p[j]; l++; } if (l) s ^= (l - 1) & 1; } return s; }
static const u32 ALL = 0xffffff;
static const u32 FBs = maskof(FACE, [](int f) { return f > 3; }), UDs = maskof(FACE, [](int f) { return f == 2 || f == 3; }), RLs = maskof(FACE, [](int f) { return f < 2; }),
                 Bm = maskof(FACE, [](int f) { return f == 4; }), LOW = maskof(WCLASS, [](int f) { return f == 0; }), SPOTS = ALL & ~FBs;
static int costOf(const BM& m, int met) { if (m.t >= 10) return met == 2 ? 1 : 2; bool outer = m.i == 0 || m.j == 3; int w = m.j - m.i + 1; return met == 2 ? 1 : met == 1 ? (outer ? 1 : 2) : w; }  // as cost() in stages.cpp
static bool singleOuter(const BM& m) { return m.i == m.j && (m.i == 0 || m.i == 3); }
static bool inH2(const BM& m) { return m.t == 2 || (singleOuter(m) && m.ax != 2); }                 // as H2() in stages.cpp
static bool inS2(const BM& m) { return inH2(m) || (m.ax == 2 && m.i >= 1 && m.j <= 2); }            // as S2() in stages.cpp
static bool keepsFB(const BM& m) { return mk(m.x)(FBs) == FBs; }                                    // the largest usable set: 43 moves

//====================================================================================================== moves
// MOVES = the 63 block moves of up4.h, then four compounds (ids 63..66): outer layer 0 turned t, then outer layer 3 turned t,
// about the L/R axis (ax 0) and the D/U axis (ax 1), t = 1, 3.  t >= 10 marks a compound (t - 10 = the turn of each layer).
// Physically a compound is the inner double block (layers 1-2) turned 4-t, then a re-grip by a whole-cube rotation; checked
// below on corners, wings and centres, and proved in Lean (T47_btm).
static vector<BM> mkMoves() {
  vector<BM> v(BMV, BMV + NBM);
  auto find = [](int ax, int i, int j, int t) { for (int m = 0; m < NBM; m++) if (BMV[m].ax == ax && BMV[m].i == i && BMV[m].j == j && BMV[m].t == t) return m; return -1; };
  for (int ax = 0; ax < 2; ax++) for (int t = 1; t <= 3; t += 2) {
    int a = find(ax, 0, 0, t), b = find(ax, 3, 3, t), in = find(ax, 1, 2, 4 - t); CHECK(a >= 0 && b >= 0 && in >= 0, "compound parts");
    BM c; c.ax = ax; c.i = 0; c.j = 3; c.t = 10 + t;
    for (int k = 0; k < 24; k++) { c.c[k] = BMV[b].c[BMV[a].c[k]]; c.w[k] = BMV[b].w[BMV[a].w[k]]; c.x[k] = BMV[b].x[BMV[a].x[k]]; }
    int hits = 0;  // compound = inner block (4-t), then a proper whole-cube rotation, on all three piece kinds
    for (int s = 0; s < 48; s++) { bool eq = SYM[s].det == 1; for (int k = 0; k < 24 && eq; k++) eq = SYM[s].c[BMV[in].c[k]] == c.c[k] && SYM[s].w[BMV[in].w[k]] == c.w[k] && SYM[s].x[BMV[in].x[k]] == c.x[k]; hits += eq; }
    CHECK(hits == 1, "compound is not an inner block followed by one rotation");
    v.push_back(c); }
  return v;
}
static const vector<BM> MOVES = mkMoves();
static const int NMOVES = MOVES.size();
static bool isCompound(const BM& m) { return m.t >= 10; }
static const bool ALLFB = getenv("S2_ALLFB") && atoi(getenv("S2_ALLFB"));  // all 35 FB classes are start columns
struct Mv { int id, cost, pf; };  // index in BMV, cost, 1 if the move changes the wing parity

struct Perm { u8 w[24], x[24]; bool operator==(const Perm& o) const { return !memcmp(w, o.w, 24) && !memcmp(x, o.x, 24); } };
static Perm permOf(const BM& m) { Perm p; memcpy(p.w, m.w, 24); memcpy(p.x, m.x, 24); return p; }
static Perm permOf(const SY& m) { Perm p; memcpy(p.w, m.w, 24); memcpy(p.x, m.x, 24); return p; }
static Perm then(const Perm& a, const Perm& b) { Perm p; for (int i = 0; i < 24; i++) { p.w[i] = b.w[a.w[i]]; p.x[i] = b.x[a.x[i]]; } return p; }  // first a, then b
static Perm inverse(const Perm& a) { Perm p; for (int i = 0; i < 24; i++) { p.w[a.w[i]] = i; p.x[a.x[i]] = i; } return p; }

enum Design { OLD2, OLD4, EXT, EXT47 };
// OLD2  move set S2, the two goals of stages.cpp, C over all 12,870 patterns: reproduces the published layer sizes
// OLD4  move set S2, four goals, C up to complement (6,435).  The FB pattern never leaves its 12-orbit, so it is not stored.
// EXT   all 43 moves that keep F/B colours on F/B spots, four goals, FB stored up to complement (35)

struct Model {
  int met; Design des; int NC, NF, bits;  // columns: NC centre classes x NF FB classes x 2 parities; bits = 2*NF per centre class
  vector<int> g16; vector<Mv> all, mv;    // all allowed moves; mv = those kept after removing duplicates
  vector<MT> gw, gx; vector<int> inv16, cw, cx;
  // wing sets
  u32 base[4096]; u16 rk[4096]; vector<u32> sets, cls; vector<u32> rep; vector<u8> orb; u32 NR = 0;  // cls = row<<5 | a, a(S) = rep[row]
  u32 rank(u32 s) const { return base[s >> 12] + rk[s & 4095]; }
  // centre and FB classes
  vector<u16> cr; vector<u32> cu; vector<u8> fr; vector<u32> fu; vector<int> f12;  // f12 = the FB classes of the 12-orbit
  int cidx(u32 m) const { u32 v = pextS(m, SPOTS); if (des != OLD2 && !(v & 1)) v ^= 0xffff; return cr[v]; }
  int fidx(u32 m) const { if (NF == 1) return 0; u32 v = pextS(m, FBs); if (!(v & 1)) v ^= 0xff; return fr[v]; }
  int nA() const { return 32; }
  int stabOf(u32 r) const { return 32 / orb[r]; }
  u32 actS(int a, u32 s) const { u32 t = gw[a >> 1](s); return a & 1 ? t ^ ALL : t; }
  u32 actCmask(int a, u32 m) const { int g = a >> 1; u32 t = gx[g](m); if (des == OLD2 && ((a & 1) ^ cw[g] ^ cx[g])) t ^= SPOTS; return t; }
  vector<vector<u16>> cA, cM; vector<vector<u8>> fA, fM;  // actions of A and of the moves on centre and FB classes
  double Nstates() const { return 2704156.0 * 12870 * 2 * (NF == 35 ? 70 : 1); }
  int mult() const { return (des == OLD2 ? 1 : 2) * (NF == 35 ? 2 : 1); }  // states per (S, column)

  Model(int met_, Design d) : met(met_), des(d) {
    NF = des >= EXT ? 35 : 1; NC = des == OLD2 ? 12870 : 6435; bits = 2 * NF;
    for (int s = 0; s < 48; s++) if (mk(SYM[s].x)(FBs) == FBs) g16.push_back(s);
    CHECK(g16.size() == 16, "symmetry group");
    for (int s : g16) { gw.push_back(mk(SYM[s].w)); gx.push_back(mk(SYM[s].x)); cw.push_back(gw.back()(LOW) != LOW); cx.push_back(gx.back()(UDs) != UDs);
      CHECK(!sgnp(SYM[s].w), "odd symmetry"); u32 l = gw.back()(LOW), c = gx.back()(UDs); CHECK((l == LOW || l == (ALL ^ LOW)) && (c == UDs || c == RLs), "symmetry does not keep the goals"); }
    for (int a = 0; a < 16; a++) for (int b = 0; b < 16; b++) if (then(permOf(SYM[g16[a]]), permOf(SYM[g16[b]])) == permOf(SYM[g16[0]])) inv16.push_back(b);
    Perm id; for (int i = 0; i < 24; i++) id.w[i] = id.x[i] = i; CHECK(permOf(SYM[g16[0]]) == id && inv16.size() == 16, "group table");
    // moves
    for (int m = 0; m < (des == EXT47 ? NMOVES : NBM); m++) if (des >= EXT ? keepsFB(MOVES[m]) : inS2(MOVES[m])) {
      int q = 0; if (isCompound(MOVES[m])) q = 0; else if (MOVES[m].t != 2) for (int l = MOVES[m].i; l <= MOVES[m].j; l++) q ^= l == 1 || l == 2;
      CHECK(q == sgnp(MOVES[m].w), "wing parity of a move"); CHECK(mk(MOVES[m].x)(FBs) == FBs, "move leaves the F/B spots"); all.push_back({m, costOf(MOVES[m], met), q}); }
    CHECK(des != EXT47 || all.size() == 47, "ext47 must have 47 moves");
    auto findMove = [&](const Perm& p) { for (auto& m : all) if (permOf(MOVES[m.id]) == p) return &m; return (Mv*)0; };
    for (int s : g16) for (auto& m : all) { Perm g = permOf(SYM[s]); Mv* q = findMove(then(then(inverse(g), permOf(MOVES[m.id])), g)); CHECK(q && q->cost == m.cost, "move set not closed under symmetry"); }
    // A move that is another move of the same cost followed by a rotation of the whole cube leads to the same class: keep one of them.
    // A cost-2 move that is two cost-1 moves, up to a rotation, is not needed.
    vector<Mv> one; for (auto& m : all) if (m.cost == 1) one.push_back(m);
    for (auto& m : all) { bool dup = false; Perm p = permOf(MOVES[m.id]);
      for (auto& k : mv) if (k.cost == m.cost) for (int s : g16) if (SYM[s].det == 1 && then(permOf(MOVES[k.id]), permOf(SYM[s])) == p) dup = true;
      if (m.cost == 2 && !dup) for (auto& a : one) for (auto& b : one) { Perm ab = then(permOf(MOVES[a.id]), permOf(MOVES[b.id])); for (int s : g16) if (SYM[s].det == 1 && then(ab, permOf(SYM[s])) == p) dup = true; }
      if (!dup) mv.push_back(m); }
    // wing sets, ranked by (upper 12 bits, lower 12 bits)
    { int n[13] = {}; for (int v = 0; v < 4096; v++) rk[v] = n[__builtin_popcount(v)]++; u32 c = 0; for (int h = 0; h < 4096; h++) { base[h] = c; c += n[12 - __builtin_popcount(h)]; } CHECK(c == 2704156, "wing set count"); }
    sets.resize(2704156); for (u32 h = 0; h < 4096; h++) for (u32 l = 0; l < 4096; l++) if (__builtin_popcount(h) + __builtin_popcount(l) == 12) sets[rank(h << 12 | l)] = h << 12 | l;
    cls.assign(sets.size(), ~0u);
    for (u32 i = 0; i < sets.size(); i++) if (cls[i] == ~0u) { int o = 0; for (int a = 0; a < 32; a++) { u32 j = rank(actS(a, sets[i])); if (cls[j] == ~0u) { cls[j] = NR << 5 | (inv16[a >> 1] << 1 | (a & 1)); o++; } } rep.push_back(sets[i]); orb.push_back(o); NR++; }
    u64 tot = 0; for (u32 r = 0; r < NR; r++) tot += orb[r]; CHECK(tot == sets.size(), "orbit sizes");
    for (u32 i = 0; i < sets.size(); i += 97) CHECK(actS(cls[i] & 31, sets[i]) == rep[cls[i] >> 5], "class table");
    // centre classes, FB classes
    cr.assign(65536, 0xffff); for (u32 v = 0; v < 65536; v++) if (__builtin_popcount(v) == 8 && (des == OLD2 || (v & 1))) { cr[v] = cu.size(); cu.push_back(pdepS(v, SPOTS)); } CHECK((int)cu.size() == NC, "centre classes");
    if (NF == 35) { fr.assign(256, 255); for (u32 v = 0; v < 256; v++) if (__builtin_popcount(v) == 4 && (v & 1)) { fr[v] = fu.size(); fu.push_back(pdepS(v, FBs)); } CHECK(fu.size() == 35, "FB classes"); } else fu = {Bm};
    vector<u32> o12 = {Bm}; for (size_t k = 0; k < o12.size(); k++) for (int m = 0; m < NBM; m++) if (inH2(BMV[m])) { u32 t = mk(BMV[m].x)(o12[k]); if (!count(o12.begin(), o12.end(), t)) o12.push_back(t); }
    CHECK(o12.size() == 12, "FB orbit"); pat12 = o12; set<int> fs; for (u32 p : o12) { CHECK(count(o12.begin(), o12.end(), p ^ FBs), "FB orbit not closed under complement"); fs.insert(fidx(p)); } f12.assign(fs.begin(), fs.end()); CHECK((int)f12.size() == (NF == 35 ? 6 : 1), "FB orbit classes");
    for (auto& g : gx) for (u32 p : o12) CHECK(count(o12.begin(), o12.end(), g(p)), "FB orbit not closed under symmetry");
    for (int a = 0; a < 32; a++) { vector<u16> v(NC); for (int c = 0; c < NC; c++) v[c] = cidx(actCmask(a, cu[c])); cA.push_back(v); vector<u8> w(NF); for (int f = 0; f < NF; f++) w[f] = fidx(gx[a >> 1](fu[f])); fA.push_back(w); }
    for (auto& m : mv) { MT x = mk(MOVES[m.id].x); vector<u16> v(NC); for (int c = 0; c < NC; c++) v[c] = cidx(x(cu[c])); cM.push_back(v); vector<u8> w(NF); for (int f = 0; f < NF; f++) w[f] = fidx(x(fu[f])); fM.push_back(w); }
  }
  vector<u32> pat12;
  vector<int> startFB() const { if (ALLFB && NF == 35) { vector<int> v; for (int i = 0; i < 35; i++) v.push_back(i); return v; } return f12; }
  string tag() const { static const char* n[4] = {"old2", "old4", "ext", "ext47"}; return string(n[des]) + (ALLFB && NF == 35 ? "_all" : ""); }
  struct Goal { u32 S, C; };
  vector<Goal> goals() const { if (des == OLD2) return {{LOW, UDs}, {ALL ^ LOW, RLs}}; return {{LOW, UDs}, {ALL ^ LOW, UDs}, {LOW, RLs}, {ALL ^ LOW, RLs}}; }
};
static const char* METN[3] = {"SSTM", "OBTM", "BTM"};
static const char* DESN[4] = {"old2", "old4", "ext", "ext47"};
