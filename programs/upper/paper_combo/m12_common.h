// m12_common.h -- shared geometry of the merged stages 1 and 2, used by the programs of this folder and of pilot/.
//
// Merged state (all masks are 24-bit sets of positions from ../up4.h):
//   a   = centre spots holding the B/F colour pair ("pair A", 8 spots)
//   a1  = centre spots holding colour B (4 of the 8 in a)            -- a, a1: the stage 1 coordinate
//   b   = centre spots holding the U/D colour pair ("pair B", 8 of the 16 spots outside a)
//   w   = wing positions holding the wings labelled "low" (12 of 24)
//   par = sign of the wing permutation                                 -- b, w, par: the stage 2 coordinate
// Moves act on positions (content at i moves to d[i]); par changes by the sign of the move's wing permutation.
// Only ../up4.h is used for geometry.
#pragma once
#include "../up4.h"
#include <mach/mach.h>
#include <unistd.h>
#include <sys/stat.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <vector>
using namespace std;
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef unsigned __int128 u128;
static const u32 ALL = 0xffffff;

[[noreturn]] static void die(const char* f, ...) {
  va_list a;
  va_start(a, f);
  fflush(stdout);
  printf("FATAL: ");
  vprintf(f, a);
  printf("\n");
  fflush(stdout);
  va_end(a);
  _exit(1);
}
#define CHECK(x, ...) \
  do {                \
    if (!(x)) die(__VA_ARGS__); \
  } while (0)

static const chrono::steady_clock::time_point T0 = chrono::steady_clock::now();
static double el() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); }
static u64 footprint() {
  task_vm_info_data_t v;
  mach_msg_type_number_t n = TASK_VM_INFO_COUNT;
  return task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&v, &n) == KERN_SUCCESS ? v.phys_footprint : 0;
}
static u64 MEMCAP = 1900000000ull;  // 1.9 GB while another heavy job runs; raise with M12_MEMCAP (bytes)
static void startWatchdog() {
  if (const char* e = getenv("M12_MEMCAP")) MEMCAP = strtoull(e, 0, 10);
  thread([] {
    for (;;) {
      u64 f = footprint();
      if (f > MEMCAP) die("memory footprint %.2f GB exceeds the cap %.2f GB", f / 1e9, MEMCAP / 1e9);
      this_thread::sleep_for(chrono::milliseconds(100));
    }
  }).detach();
}
static int NT = 6;  // threads; M12_THREADS overrides
template<class F> static void par(size_t N, size_t ch, F f) {
  atomic<size_t> nx(0);
  vector<thread> th;
  ch = max<size_t>(1, ch);
  for (int t = 0; t < NT; t++)
    th.emplace_back([&, t] {
      for (;;) {
        size_t a = nx.fetch_add(ch);
        if (a >= N) return;
        f(a, min(N, a + ch), t);
      }
    });
  for (auto& t : th) t.join();
}

//------------------------------------------------------------------------------------------ masks and permutations
struct MT {
  u32 t[3][256];
  inline u32 operator()(u32 s) const { return t[0][s & 255] | t[1][s >> 8 & 255] | t[2][s >> 16]; }
};
static MT mkT(const u8* d) {
  MT r;
  for (int b = 0; b < 3; b++)
    for (int v = 0; v < 256; v++) {
      u32 o = 0;
      for (int k = 0; k < 8; k++)
        if (v >> k & 1) o |= 1u << d[b * 8 + k];
      r.t[b][v] = o;
    }
  return r;
}
static u32 mpS(const u8* d, u32 s) {
  u32 o = 0;
  for (int i = 0; i < 24; i++)
    if (s >> i & 1) o |= 1u << d[i];
  return o;
}
static u32 faceMask(int f) {
  u32 r = 0;
  for (int i = 0; i < 24; i++)
    if (FACE[i] == f) r |= 1u << i;
  return r;
}
static int permSign(const u8* p, int n) {
  int s = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++) s ^= p[j] > p[i];
  return s;
}
static int moveCost(const BM& m, int metric) {  // metric 0 SSTM, 1 OBTM, 2 BTM (as stages.cpp)
  bool o = m.i == 0 || m.j == 3;
  int w = m.j - m.i + 1;
  return metric == 2 ? 1 : metric == 1 ? (o ? 1 : 2) : w;
}
static bool singleOuter(const BM& m) { return m.i == m.j && (m.i == 0 || m.i == 3); }
static bool isH2(const BM& m) { return m.t == 2 || (singleOuter(m) && m.ax != 2); }
static bool isS2(const BM& m) { return isH2(m) || (m.ax == 2 && m.i >= 1 && m.j <= 2); }
static const char* metricName(int m) { return m == 0 ? "SSTM" : m == 1 ? "OBTM" : "BTM"; }

//------------------------------------------------------------------------------------------ ranking of k-subsets (colex)
static u64 BINOM[65][65];
static u32 RTAB[3][25][256];  // rank contribution of byte i with c set bits below it
static u8 PEXT8[256][256];    // pext of a byte
static void initRank() {
  for (int n = 0; n <= 64; n++) {
    BINOM[n][0] = 1;
    for (int k = 1; k <= n; k++) BINOM[n][k] = BINOM[n - 1][k - 1] + (k <= n - 1 ? BINOM[n - 1][k] : 0);
  }
  for (int i = 0; i < 3; i++)
    for (int c = 0; c < 25; c++)
      for (int v = 0; v < 256; v++) {
        u32 r = 0;
        int k = c;
        for (int j = 0; j < 8; j++)
          if (v >> j & 1) {
            k++;
            r += k <= 24 ? (u32)BINOM[8 * i + j][k] : 0;
          }
        RTAB[i][c][v] = r;
      }
  for (int m = 0; m < 256; m++)
    for (int v = 0; v < 256; v++) {
      int o = 0, k = 0;
      for (int j = 0; j < 8; j++)
        if (m >> j & 1) {
          if (v >> j & 1) o |= 1 << k;
          k++;
        }
      PEXT8[m][v] = o;
    }
}
static inline u32 rankSet(u32 s) {  // colex rank of a subset of 0..23 among subsets of the same size
  int c0 = __builtin_popcount(s & 255), c1 = c0 + __builtin_popcount(s >> 8 & 255);
  return RTAB[0][0][s & 255] + RTAB[1][c0][s >> 8 & 255] + RTAB[2][c1][s >> 16];
}
static inline u32 pext24(u32 v, u32 m) {
  u32 m0 = m & 255, m1 = m >> 8 & 255, m2 = m >> 16;
  int c0 = __builtin_popcount(m0), c1 = __builtin_popcount(m1);
  return PEXT8[m0][v & 255] | (u32)PEXT8[m1][v >> 8 & 255] << c0 | (u32)PEXT8[m2][v >> 16] << (c0 + c1);
}
static inline u32 pdep24(u32 v, u32 m) {
  u32 r = 0;
  for (; m; m &= m - 1, v >>= 1)
    if (v & 1) r |= m & -m;
  return r;
}
static vector<u32> unrankList(int n, int k) {  // all k-subsets of 0..n-1 in rank order
  vector<u32> v;
  for (u32 m = 0; m < (1u << n); m++)
    if (__builtin_popcount(m) == k) v.push_back(m);
  sort(v.begin(), v.end(), [](u32 a, u32 b) { return rankSet(a) < rankSet(b); });
  return v;
}

//------------------------------------------------------------------------------------------ geometry
static u32 FBs, UDs, RLs, LOW, Bface;
static vector<u32> P12;  // masks of colour B on the FB spots reachable from the solved B face by H2 moves (stage 1's 12 patterns)
static MT MX[NBM], MW[NBM];
static u8 MSG[NBM];  // sign of the wing permutation of each move
static MT SX[48], SW[48];
static int SDET[48];
struct St {
  u32 a, a1, b, w;
  u8 par;
};
static inline bool operator<(const St& x, const St& y) { return tie(x.a, x.a1, x.b, x.w, x.par) < tie(y.a, y.a1, y.b, y.w, y.par); }
static inline bool operator==(const St& x, const St& y) { return x.a == y.a && x.a1 == y.a1 && x.b == y.b && x.w == y.w && x.par == y.par; }
static inline St applyMove(int m, const St& s) { return {MX[m](s.a), MX[m](s.a1), MX[m](s.b), MW[m](s.w), (u8)(s.par ^ MSG[m])}; }
static vector<u32> closure(u32 start, function<bool(const BM&)> use) {
  vector<u32> v{start};
  set<u32> D{start};
  for (size_t k = 0; k < v.size(); k++)
    for (int m = 0; m < NBM; m++)
      if (use(BMV[m])) {
        u32 t = MX[m](v[k]);
        if (D.insert(t).second) v.push_back(t);
      }
  sort(v.begin(), v.end());
  return v;
}
static void initGeometry() {
  initRank();
  for (int m = 0; m < NBM; m++) {
    MX[m] = mkT(BMV[m].x);
    MW[m] = mkT(BMV[m].w);
    MSG[m] = permSign(BMV[m].w, 24);
  }
  for (int s = 0; s < 48; s++) {
    SX[s] = mkT(SYM[s].x);
    SW[s] = mkT(SYM[s].w);
    SDET[s] = SYM[s].det;
  }
  RLs = faceMask(0) | faceMask(1);
  UDs = faceMask(2) | faceMask(3);
  FBs = faceMask(4) | faceMask(5);
  Bface = faceMask(4);
  LOW = 0;
  for (int i = 0; i < 24; i++)
    if (WCLASS[i] == 0) LOW |= 1u << i;
  P12 = closure(Bface, isH2);
  CHECK(P12.size() == 12, "P12 has %zu patterns", P12.size());
}
// The goal set: the solved cube turned by any rotation, with any of the 12 stage-1 patterns of pair A.
// Stage 2's goals are exactly the members with a = FBs (see stages.cpp stage2()).
static vector<St> goalSet() {
  set<St> g;
  for (int q = 0; q < 48; q++)
    if (SDET[q] == 1)
      for (u32 p : P12) g.insert({SX[q](FBs), SX[q](p), SX[q](UDs), SW[q](LOW), 0});
  return vector<St>(g.begin(), g.end());
}

//------------------------------------------------------------------------------------------ symmetries of the merged problem
// Candidate maps: a cube symmetry g acting on positions, optionally combined with renaming the colours of pair A (ac),
// exchanging the names of pairs B and C (bc), and complementing the low-wing set (lc).  The wing parity is left unchanged.
struct Sym {
  int g;
  bool ac, bc, lc;
};
static inline St applySym(const Sym& y, const St& s) {
  St o;
  o.a = SX[y.g](s.a);
  o.a1 = SX[y.g](s.a1);
  if (y.ac) o.a1 ^= o.a;
  o.b = SX[y.g](s.b);
  if (y.bc) o.b = ALL ^ o.a ^ o.b;
  o.w = SW[y.g](s.w);
  if (y.lc) o.w ^= ALL;
  o.par = s.par;
  return o;
}
static St randomState(mt19937_64& rng) {
  auto pick = [&](u32 from, int k) {
    vector<int> p;
    for (int i = 0; i < 24; i++)
      if (from >> i & 1) p.push_back(i);
    shuffle(p.begin(), p.end(), rng);
    u32 m = 0;
    for (int i = 0; i < k; i++) m |= 1u << p[i];
    return m;
  };
  St s;
  s.a = pick(ALL, 8);
  s.a1 = pick(s.a, 4);
  s.b = pick(ALL ^ s.a, 8);
  s.w = pick(ALL, 12);
  s.par = rng() & 1;
  return s;
}
// all candidates that keep the goal set; each is checked to map every move to a move of the same cost in every metric
static vector<Sym> symmetryGroup(bool verbose) {
  vector<St> G = goalSet();
  set<St> GS(G.begin(), G.end());
  vector<Sym> out;
  mt19937_64 rng(1);
  vector<St> R;
  for (int i = 0; i < 24; i++) R.push_back(randomState(rng));
  for (int g = 0; g < 48; g++)
    for (int f = 0; f < 8; f++) {
      Sym y{g, (bool)(f & 1), (bool)(f & 2), (bool)(f & 4)};
      bool ok = true;
      for (auto& s : G) ok &= GS.count(applySym(y, s)) > 0;
      if (!ok) continue;
      for (int m = 0; m < NBM; m++) {  // y(m s) = m' y(s) for one m' of the same cost in all metrics
        int hit = 0;
        for (int m2 = 0; m2 < NBM; m2++) {
          bool same = true;
          for (auto& s : R)
            if (!(applySym(y, applyMove(m, s)) == applyMove(m2, applySym(y, s)))) {
              same = false;
              break;
            }
          if (same) {
            hit++;
            for (int mt = 0; mt < 3; mt++) CHECK(moveCost(BMV[m], mt) == moveCost(BMV[m2], mt), "symmetry changes a move cost");
          }
        }
        CHECK(hit >= 1, "symmetry (%d,%d,%d,%d) does not map move %d to a move", g, y.ac, y.bc, y.lc, m);
      }
      out.push_back(y);
    }
  if (verbose) printf("symmetry candidates keeping the %zu goals: %zu of 384\n", G.size(), out.size());
  return out;
}
