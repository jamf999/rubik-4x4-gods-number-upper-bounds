// cube.h -- reviewer's own 4x4x4 geometry for the SSTM 52 review.  Built from integer coordinates; nothing from ../up4.h is used here
// (geocheck.cpp compares the two).
//
// Cubies sit at odd coordinates in {-3,-1,1,3}^3.  A centre spot has exactly one coordinate +-3, a wing place exactly two, a corner three.
// SSTM: the unit move is one layer turned by 90, 180 or 270 degrees.  There are 3 axes x 4 layers x 3 = 36 of them, each costs 1.  A block of
// w neighbouring layers costs w and equals w unit moves, so the distance in unit moves is the SSTM distance.
#pragma once
#include <mach/mach.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
using std::vector;

//------------------------------------------------------------------------------------------------ failure, clock, memory guard, threads
[[noreturn]] static void stop(const char* f, ...) {
  va_list a;
  va_start(a, f);
  fflush(stdout);
  printf("STOP: ");
  vprintf(f, a);
  printf("\n");
  fflush(stdout);
  va_end(a);
  _Exit(1);
}
#define NEED(x, ...) ((x) ? (void)0 : stop(__VA_ARGS__))
static const auto CLK = std::chrono::steady_clock::now();
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - CLK).count(); }
static u64 footprintNow() {
  task_vm_info_data_t v;
  mach_msg_type_number_t n = TASK_VM_INFO_COUNT;
  return task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&v, &n) == KERN_SUCCESS ? v.phys_footprint : 0;
}
static std::atomic<u64> peakFoot(0);
static void guardMemory(double gb) {  // the program ends itself above gb (never more than 7)
  if (const char* e = getenv("R52_CAP_GB")) gb = atof(e);
  NEED(gb <= 7.0, "a cap above 7 GB is refused");
  const u64 cap = (u64)(gb * 1e9);
  std::thread([cap] {
    for (;;) {
      u64 m = footprintNow();
      if (m > peakFoot) peakFoot = m;
      if (m > cap) stop("memory %.2f GB exceeds the cap of %.2f GB", m / 1e9, cap / 1e9);
      std::this_thread::sleep_for(std::chrono::milliseconds(40));
    }
  }).detach();
}
static int threadsWanted() {
  static const int n = getenv("R52_THREADS") ? atoi(getenv("R52_THREADS")) : 6;
  return n;
}
template <class F> static void inParallel(size_t N, size_t chunk, F f) {  // f(i, thread) for i < N
  std::atomic<size_t> next(0);
  vector<std::thread> t;
  for (int k = 0; k < threadsWanted(); k++)
    t.emplace_back([&, k] {
      for (;;) {
        size_t a = next.fetch_add(chunk);
        if (a >= N) return;
        for (size_t i = a, e = std::min(N, a + chunk); i < e; i++) f(i, k);
      }
    });
  for (auto& x : t) x.join();
}

//------------------------------------------------------------------------------------------------ places, turns, symmetries
struct P3 {
  int c[3];
  bool operator==(const P3& o) const { return c[0] == o.c[0] && c[1] == o.c[1] && c[2] == o.c[2]; }
};
typedef std::array<u8, 24> Pm;  // to[i] = the place where the content of place i goes
static P3 quarterTurn(const P3& p, int ax, int t) {  // t right-handed quarter turns about the axis ax
  P3 q = p;
  const int u = (ax + 1) % 3, v = (ax + 2) % 3;
  for (int k = 0; k < t; k++) {
    int a = q.c[u], b = q.c[v];
    q.c[u] = -b;
    q.c[v] = a;
  }
  return q;
}
static vector<P3> CENP, WINP, CORP;  // centre spots, wing places, corner places
static int findP(const vector<P3>& L, const P3& p) {
  for (size_t i = 0; i < L.size(); i++) if (L[i] == p) return (int)i;
  stop("a place is not in the list");
}
static int parityOf(const u8* p, int n) {  // parity of a permutation, by cycles
  u32 seen = 0;
  int s = 0;
  for (int i = 0; i < n; i++) {
    int l = 0;
    for (int j = i; !(seen >> j & 1); j = p[j]) seen |= 1u << j, l++;
    if (l) s ^= (l - 1) & 1;
  }
  return s;
}
struct Turn { int ax, lay, t; Pm c, w; u8 k[8]; int wodd, kodd; };  // unit move: centre spots, wing places, corner places; parities on wings and corners
struct Rig { int m[3][3]; int det; Pm c, w; u8 k[8]; int kodd; };  // cube symmetry (rotation if det = 1)
static Turn TU[36];
static Rig RG[48];
static P3 applyM(const int m[3][3], const P3& p) {
  P3 q;
  for (int i = 0; i < 3; i++) q.c[i] = m[i][0] * p.c[0] + m[i][1] * p.c[1] + m[i][2] * p.c[2];
  return q;
}
static inline int unitIndex(int ax, int lay, int t) { return ax * 12 + lay * 3 + t - 1; }

//------------------------------------------------------------------------------------------------ sets of places as 24-bit masks
struct Im {  // image of a set under a place map
  u32 t[3][256];
  Im() {}
  explicit Im(const u8* p) { set(p); }
  void set(const u8* p) {
    for (int b = 0; b < 3; b++) {
      t[b][0] = 0;
      for (int k = 0; k < 8; k++) {
        const u32 bit = 1u << p[8 * b + k];
        for (int v = 0; v < 1 << k; v++) t[b][v | 1 << k] = t[b][v] | bit;
      }
    }
  }
  inline u32 operator()(u32 s) const { return t[0][s & 255] | t[1][s >> 8 & 255] | t[2][s >> 16]; }
};
static const u32 ALL24 = 0xffffff;
static inline u32 squeeze(u32 v, u32 m) { u32 r = 0; for (int k = 0; m; m &= m - 1, k++) r |= (v >> __builtin_ctz(m) & 1) << k; return r; }  // bits of v at the places of m
static inline u32 spread(u32 v, u32 m) { u32 r = 0; for (; m; m &= m - 1, v >>= 1) if (v & 1) r |= m & -m; return r; }
static Im UC[36], UW[36], GC[48], GW[48];
static u32 AXS[3];            // the 8 centre spots of the two faces on axis x, y, z
static u32 FACES[6];          // 2*axis + (positive side)
static u32 LOWS;              // 12 wing places: one orbit of the wings under the stage 3 moves (below); the other orbit is its complement
static u8 MATE[24];           // the other wing place of the same edge
static vector<u32> PAT12;     // the 12 stage 3 patterns of one colour on the z axis: orbit of one z face under the stage 3 moves
static vector<u32> PATX[3];   // the same on every axis (images under rotations)
static int GINV[48];
// Stage 3 moves (definition from ../stages.cpp, H2): half turns of every layer, and any turn of the outer layers of x and y.
static bool stage3Move(const Turn& u) { return u.t == 2 || (u.ax != 2 && (u.lay == 0 || u.lay == 3)); }
static int axisOfMask(u32 m) { return m == AXS[0] ? 0 : m == AXS[1] ? 1 : m == AXS[2] ? 2 : -1; }
static bool contains(const vector<u32>& v, u32 x) { return std::find(v.begin(), v.end(), x) != v.end(); }

static void buildCube() {
  for (int z = -3; z <= 3; z += 2) for (int y = -3; y <= 3; y += 2) for (int x = -3; x <= 3; x += 2) {
    P3 p{{x, y, z}};
    int e = (abs(x) == 3) + (abs(y) == 3) + (abs(z) == 3);
    if (e == 1) CENP.push_back(p);
    if (e == 2) WINP.push_back(p);
    if (e == 3) CORP.push_back(p);
  }
  NEED(CENP.size() == 24 && WINP.size() == 24 && CORP.size() == 8, "piece counts");
  for (int ax = 0; ax < 3; ax++) for (int l = 0; l < 4; l++) for (int t = 1; t < 4; t++) {
    Turn& u = TU[unitIndex(ax, l, t)];
    u.ax = ax, u.lay = l, u.t = t;
    auto f = [&](const P3& p) { return p.c[ax] == 2 * l - 3 ? quarterTurn(p, ax, t) : p; };
    for (int i = 0; i < 24; i++) u.c[i] = findP(CENP, f(CENP[i])), u.w[i] = findP(WINP, f(WINP[i]));
    for (int i = 0; i < 8; i++) u.k[i] = findP(CORP, f(CORP[i]));
    u.wodd = parityOf(u.w.data(), 24), u.kodd = parityOf(u.k, 8);
    NEED(u.wodd == ((l == 1 || l == 2) && t != 2), "wing parity of a layer turn");
  }
  int n = 0;
  int pr[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
  for (auto& q : pr) for (int s = 0; s < 8; s++) {
    Rig& g = RG[n];
    memset(g.m, 0, sizeof g.m);
    for (int i = 0; i < 3; i++) g.m[i][q[i]] = s >> i & 1 ? -1 : 1;
    auto& m = g.m;
    g.det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    for (int i = 0; i < 24; i++) g.c[i] = findP(CENP, applyM(m, CENP[i])), g.w[i] = findP(WINP, applyM(m, WINP[i]));
    for (int i = 0; i < 8; i++) g.k[i] = findP(CORP, applyM(m, CORP[i]));
    g.kodd = parityOf(g.k, 8);
    NEED(parityOf(g.w.data(), 24) == 0, "a cube symmetry is odd on the wing places");
    n++;
  }
  NEED(n == 48, "48 symmetries");
  for (int g = 0; g < 48; g++) {
    GINV[g] = -1;
    for (int h = 0; h < 48; h++) {
      bool id = true;
      for (int i = 0; i < 24 && id; i++) id = RG[h].c[RG[g].c[i]] == i;
      if (id) GINV[g] = h;
    }
    NEED(GINV[g] >= 0, "inverse symmetry");
    for (int i = 0; i < 24; i++) NEED(RG[GINV[g]].w[RG[g].w[i]] == i, "inverse on wings");
  }
  for (int u = 0; u < 36; u++) UC[u].set(TU[u].c.data()), UW[u].set(TU[u].w.data());
  for (int g = 0; g < 48; g++) GC[g].set(RG[g].c.data()), GW[g].set(RG[g].w.data());
  for (int f = 0; f < 6; f++) FACES[f] = 0;
  for (int i = 0; i < 24; i++) for (int a = 0; a < 3; a++) if (abs(CENP[i].c[a]) == 3) FACES[2 * a + (CENP[i].c[a] > 0)] |= 1u << i;
  for (int a = 0; a < 3; a++) AXS[a] = FACES[2 * a] | FACES[2 * a + 1], NEED(__builtin_popcount(AXS[a]) == 8, "axis");
  for (int i = 0; i < 24; i++) { P3 q = WINP[i]; for (int a = 0; a < 3; a++) if (abs(q.c[a]) == 1) q.c[a] = -q.c[a]; MATE[i] = findP(WINP, q); }
  // orbit of wing place 0 under the stage 3 moves
  u32 o = 1, old = 0;
  while (o != old) { old = o; for (int u = 0; u < 36; u++) if (stage3Move(TU[u])) o |= UW[u](o); }
  NEED(__builtin_popcount(o) == 12, "LOW has %d places", __builtin_popcount(o));
  LOWS = o;
  for (int i = 0; i < 24; i++) NEED((LOWS >> i & 1) != (LOWS >> MATE[i] & 1), "LOW holds both wings of an edge");
  PAT12 = {FACES[4]};
  for (size_t k = 0; k < PAT12.size(); k++) for (int u = 0; u < 36; u++) if (stage3Move(TU[u])) { u32 q = UC[u](PAT12[k]); NEED(!(q & ~AXS[2]), "a stage 3 move leaves the z spots"); if (!contains(PAT12, q)) PAT12.push_back(q); }
  std::sort(PAT12.begin(), PAT12.end());
  NEED(PAT12.size() == 12, "%zu stage 3 patterns", PAT12.size());
  for (int g = 0; g < 48; g++) {
    int a = axisOfMask(GC[g](AXS[2]));
    NEED(a >= 0, "symmetry moves the z axis off the axes");
    for (u32 q : PAT12) if (!contains(PATX[a], GC[g](q))) PATX[a].push_back(GC[g](q));
  }
  for (int a = 0; a < 3; a++) std::sort(PATX[a].begin(), PATX[a].end()), NEED(PATX[a].size() == 12, "patterns on axis %d", a);
  NEED(PATX[2] == PAT12, "the pattern set is not closed under the symmetries of the z axis");
  for (int g = 0; g < 48; g++) if (GC[g](AXS[2]) == AXS[2]) NEED(GW[g](LOWS) == LOWS || GW[g](LOWS) == (ALL24 ^ LOWS), "a symmetry of the z axis breaks LOW/HIGH");
}

//------------------------------------------------------------------------------------------------ subset numbering
template <int K> struct SetRank {  // K-subsets of 24 places in increasing numeric order
  vector<u32> base, set;
  vector<u16> low;
  SetRank() : base(4096), low(4096) {
    int c[13] = {};
    for (int v = 0; v < 4096; v++) low[v] = c[__builtin_popcount(v)]++;
    u32 o = 0;
    for (int h = 0; h < 4096; h++) { int k = K - __builtin_popcount(h); base[h] = o; if (k >= 0 && k <= 12) o += c[k]; }
    set.reserve(o);
    for (u32 m = 0; m <= ALL24; m++) if (__builtin_popcount(m) == K) set.push_back(m);
    NEED(set.size() == o, "subset numbering");
  }
  inline u32 operator()(u32 m) const { return base[m >> 12] + low[m & 4095]; }
};

// Sign of a labelled matching, from the definition: home low places l_k (increasing) and their mates go to s_k and t_k.
static int signOfLabelling(const u8* s, const u8* t) {
  u8 p[24];
  int k = 0;
  for (int i = 0; i < 24; i++) if (LOWS >> i & 1) p[i] = s[k], p[MATE[i]] = t[k], k++;
  return parityOf(p, 24);
}
