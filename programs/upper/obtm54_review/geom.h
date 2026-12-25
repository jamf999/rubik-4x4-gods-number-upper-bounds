// geom.h -- reviewer's own 4x4x4 geometry, built from integer coordinates at start-up.  Nothing from ../up4.h or ../paper_combo is used;
// geomcheck.cpp compares it with ../up4.h.
//
// A cubie position is a point of {-3,-1,1,3}^3.  Centre spots have exactly one coordinate +-3, wing places exactly two, corners three.
// A block turn (ax, lo, hi, t) turns the layers lo..hi of axis ax (layer = (coordinate + 3) / 2) by t right-handed quarter turns.
// OBTM: a block that contains an outer face costs 1, an inner-only block costs 2; half turns cost the same as quarter turns.
// "Unit moves" are the 36 turns of the blocks [0,0], [0,1], [2,3], [3,3]; all other blocks are products of at most two of them and a
// rotation of the whole cube (geomcheck.cpp checks this on every centre, wing and corner sticker).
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
#include <numeric>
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
typedef std::array<u8, 24> Perm;  // p[i] = where the content of place i goes
static const u32 FULL24 = 0xffffff;

//------------------------------------------------------------------ utilities: failure, clock, memory cap, threads
[[noreturn]] static void fail(const char* f, ...) {
  va_list a;
  va_start(a, f);
  fflush(stdout);
  printf("FATAL: ");
  vprintf(f, a);
  printf("\n");
  fflush(stdout);
  va_end(a);
  _Exit(1);
}
#define REQUIRE(x, ...) do { if (!(x)) fail(__VA_ARGS__); } while (0)
static const std::chrono::steady_clock::time_point CLOCK0 = std::chrono::steady_clock::now();
static double secs() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - CLOCK0).count(); }
static u64 memNow() {
  task_vm_info_data_t v;
  mach_msg_type_number_t n = TASK_VM_INFO_COUNT;
  return task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&v, &n) == KERN_SUCCESS ? v.phys_footprint : 0;
}
static std::atomic<u64> memPeak(0);
// every program calls this first: it aborts itself above `gb` (RV_CAP_GB may lower or raise it, never above 7)
static void memCap(double gb) {
  if (const char* e = getenv("RV_CAP_GB")) gb = atof(e);
  REQUIRE(gb <= 7.0, "memory cap above 7 GB refused");
  u64 cap = (u64)(gb * 1e9);
  std::thread([cap] {
    for (;;) {
      u64 m = memNow();
      if (m > memPeak) memPeak = m;
      if (m > cap) fail("memory %.2f GB is over the cap %.2f GB", m / 1e9, cap / 1e9);
      std::this_thread::sleep_for(std::chrono::milliseconds(50));
    }
  }).detach();
}
static int nThreads() {
  static int n = getenv("RV_THREADS") ? atoi(getenv("RV_THREADS")) : 5;
  return n;
}
template <class F> static void parFor(size_t N, size_t chunk, F f) {  // f(index, thread)
  std::atomic<size_t> next(0);
  std::vector<std::thread> th;
  for (int t = 0; t < nThreads(); t++)
    th.emplace_back([&, t] {
      for (;;) {
        size_t a = next.fetch_add(chunk);
        if (a >= N) return;
        for (size_t i = a; i < std::min(N, a + chunk); i++) f(i, t);
      }
    });
  for (auto& x : th) x.join();
}

//------------------------------------------------------------------ positions, turns, symmetries
struct Pt {
  int x[3];
  bool operator==(const Pt& o) const { return x[0] == o.x[0] && x[1] == o.x[1] && x[2] == o.x[2]; }
  bool operator<(const Pt& o) const { return std::lexicographical_compare(x, x + 3, o.x, o.x + 3); }
};
static Pt quarter(Pt p, int ax, int t) {
  int i = (ax + 1) % 3, j = (ax + 2) % 3;
  for (; t > 0; t--) {
    int a = p.x[i], b = p.x[j];
    p.x[i] = -b;
    p.x[j] = a;
  }
  return p;
}
static inline int layerOf(int c) { return (c + 3) / 2; }
struct Cst { Pt p, n; };  // a corner sticker: cubie position and outward normal
static std::vector<Pt> CEN, WIN;
static std::vector<Cst> COR;
static int cenIdx(const Pt& p) { for (int i = 0; i < 24; i++) if (CEN[i] == p) return i; fail("centre position"); }
static int winIdx(const Pt& p) { for (int i = 0; i < 24; i++) if (WIN[i] == p) return i; fail("wing position"); }
static int corIdx(const Pt& p, const Pt& n) { for (int i = 0; i < 24; i++) if (COR[i].p == p && COR[i].n == n) return i; fail("corner sticker"); }
static int faceOf(const Pt& p) { for (int a = 0; a < 3; a++) if (abs(p.x[a]) == 3) return 2 * a + (p.x[a] > 0); fail("face"); }  // centre spots only
// faces: 0 L (x-)  1 R (x+)  2 D (y-)  3 U (y+)  4 B (z-)  5 F (z+)
struct Block { int ax, lo, hi, t; };
struct Action { Perm c, w, k; int wodd; };  // on centre spots, wing places, corner stickers; parity on wings
struct Move { Block b; Action a; int cost; };
struct Sym { int perm[3], sg[3], det; Action a; };
static std::vector<Move> MV;  // all 81 block turns except the whole cube (3-layer blocks included)
static std::vector<int> UNIT; // indices in MV of the 36 unit moves
static Sym SYMS[48];
static std::vector<int> ROTS; // indices of the 24 rotations in SY
static int oddPerm(const u8* p, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) s ^= p[i] > p[j];
  return s;
}
template <class F> static Action actionOf(F f, bool isRotationLike) {  // f maps points; normals are mapped by the same linear map
  Action A;
  for (int i = 0; i < 24; i++) A.c[i] = cenIdx(f(CEN[i], CEN[i]));
  for (int i = 0; i < 24; i++) A.w[i] = winIdx(f(WIN[i], WIN[i]));
  for (int i = 0; i < 24; i++) A.k[i] = corIdx(f(COR[i].p, COR[i].p), f(COR[i].p, COR[i].n));
  A.wodd = oddPerm(A.w.data(), 24);
  (void)isRotationLike;
  return A;
}
static Action compose(const Action& a, const Action& b) {  // first a, then b
  Action r;
  for (int i = 0; i < 24; i++) r.c[i] = b.c[a.c[i]], r.w[i] = b.w[a.w[i]], r.k[i] = b.k[a.k[i]];
  r.wodd = a.wodd ^ b.wodd;
  return r;
}
static bool sameAction(const Action& a, const Action& b) { return a.c == b.c && a.w == b.w && a.k == b.k; }

//------------------------------------------------------------------ sets of places as 24-bit masks
struct Img {  // image of a mask under a place map
  u32 t[3][256];
  Img() {}
  explicit Img(const Perm& p) {
    for (int b = 0; b < 3; b++) {
      t[b][0] = 0;
      for (int v = 1; v < 256; v++) t[b][v] = t[b][v & (v - 1)] | 1u << p[8 * b + __builtin_ctz(v)];
    }
  }
  inline u32 operator()(u32 s) const { return t[0][s & 255] | t[1][s >> 8 & 255] | t[2][s >> 16]; }
};
static Perm inverseOf(const Perm& p) { Perm q; for (int i = 0; i < 24; i++) q[p[i]] = i; return q; }
// index of a k-subset of 24 places in increasing numeric order: two small tables, high and low 12 bits
template <int K> struct SubsetIndex {
  u32 off[4096];
  u16 low[4096];
  std::vector<u32> set;
  SubsetIndex() {
    int cnt[13] = {};
    for (int v = 0; v < 4096; v++) low[v] = cnt[__builtin_popcount(v)]++;
    u32 o = 0;
    for (int h = 0; h < 4096; h++) {
      int need = K - __builtin_popcount(h);
      off[h] = o;
      if (need >= 0 && need <= 12) o += cnt[need];
    }
    for (u32 m = 0; m < 1u << 24; m++) if (__builtin_popcount(m) == K) set.push_back(m);
    REQUIRE(set.size() == o, "subset count");
  }
  inline u32 operator()(u32 m) const { return off[m >> 12] + low[m & 4095]; }
};
static inline u32 gather(u32 v, u32 m) {  // bits of v at the places of m, packed
  u32 r = 0;
  for (int k = 0; m; m &= m - 1, k++) r |= (v >> __builtin_ctz(m) & 1) << k;
  return r;
}
static inline u32 scatter(u32 v, u32 m) {
  u32 r = 0;
  for (; m; m &= m - 1, v >>= 1) if (v & 1) r |= m & -m;
  return r;
}

//------------------------------------------------------------------ the project's sets, from their definitions in ../stages.cpp
static u32 AX[3];                 // centre spots of the x (L/R), y (D/U), z (B/F) faces
static u32 FACEM[6];
static std::vector<u32> P12[3];   // pattern orbit on each axis: P12[2] = images of the B face under H2; P12[0], P12[1] = its rotations
static u32 LOWW;                  // wing places of one orbit of <U, D, L, R, F2, B2> (outer layers); the other orbit is the complement
static Perm PARTN;                // the other wing place of the same edge
static std::vector<Img> UX, UW;   // images under the 36 unit moves (centres, wings)
static std::vector<int> UODD;     // wing parity of the unit moves
static Img SXI[48], SWI[48];
static bool isH2(const Block& b) { return b.t == 2 || (b.lo == b.hi && (b.lo == 0 || b.lo == 3) && b.ax != 2); }
static u32 imageSlow(const Perm& p, u32 s) { u32 r = 0; for (int i = 0; i < 24; i++) if (s >> i & 1) r |= 1u << p[i]; return r; }
static int axisOfSet(u32 m) { for (int a = 0; a < 3; a++) if (AX[a] == m) return a; return -1; }
static bool inP12(int ax, u32 m) { return std::find(P12[ax].begin(), P12[ax].end(), m) != P12[ax].end(); }

static void geomInit() {
  for (int x = -3; x <= 3; x += 2) for (int y = -3; y <= 3; y += 2) for (int z = -3; z <= 3; z += 2) {
    Pt p{{x, y, z}};
    int o = (abs(x) == 3) + (abs(y) == 3) + (abs(z) == 3);
    if (o == 1) CEN.push_back(p);
    if (o == 2) WIN.push_back(p);
    if (o == 3) for (int a = 0; a < 3; a++) { Pt n{{0, 0, 0}}; n.x[a] = p.x[a] / 3; COR.push_back({p, n}); }
  }
  REQUIRE(CEN.size() == 24 && WIN.size() == 24 && COR.size() == 24, "piece counts");
  std::stable_sort(CEN.begin(), CEN.end(), [](const Pt& a, const Pt& b) { return faceOf(a) < faceOf(b); });
  for (int ax = 0; ax < 3; ax++) for (int lo = 0; lo < 4; lo++) for (int hi = lo; hi < 4; hi++) for (int t = 1; t < 4; t++) {
    if (lo == 0 && hi == 3) continue;
    Move m;
    m.b = {ax, lo, hi, t};
    m.a = actionOf([&](const Pt& cubie, const Pt& v) { int l = layerOf(cubie.x[ax]); return l >= lo && l <= hi ? quarter(v, ax, t) : v; }, true);
    m.cost = lo == 0 || hi == 3 ? 1 : 2;
    if (m.cost == 1 && hi - lo <= 1) UNIT.push_back(MV.size());
    MV.push_back(m);
  }
  REQUIRE(MV.size() == 81 && UNIT.size() == 36, "move counts");
  int n = 0, pr[3] = {0, 1, 2};
  do for (int s = 0; s < 8; s++) {
    Sym& y = SYMS[n];
    int inv = 0;
    for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) inv ^= pr[i] > pr[j];
    y.det = inv ? -1 : 1;
    for (int k = 0; k < 3; k++) y.perm[k] = pr[k], y.sg[k] = s >> k & 1 ? -1 : 1, y.det *= y.sg[k];
    y.a = actionOf([&](const Pt&, const Pt& v) { Pt r; for (int k = 0; k < 3; k++) r.x[k] = y.sg[k] * v.x[y.perm[k]]; return r; }, false);
    if (y.det == 1) ROTS.push_back(n);
    n++;
  } while (std::next_permutation(pr, pr + 3));
  REQUIRE(n == 48 && ROTS.size() == 24, "symmetries");
  for (int g = 0; g < 48; g++) SXI[g] = Img(SYMS[g].a.c), SWI[g] = Img(SYMS[g].a.w);
  for (int f = 0; f < 6; f++) FACEM[f] = 0;
  for (int i = 0; i < 24; i++) FACEM[faceOf(CEN[i])] |= 1u << i;
  for (int a = 0; a < 3; a++) AX[a] = FACEM[2 * a] | FACEM[2 * a + 1];
  for (int u : UNIT) UX.emplace_back(MV[u].a.c), UW.emplace_back(MV[u].a.w), UODD.push_back(MV[u].a.wodd);
  // pattern orbit: the colour-B centre spots reachable from the B face by H2 moves; then its images under rotations
  {
    std::vector<u32> v{FACEM[4]};
    for (size_t k = 0; k < v.size(); k++)
      for (auto& m : MV) if (m.b.hi - m.b.lo <= 1 && isH2(m.b)) {
        u32 t = imageSlow(m.a.c, v[k]);
        if (std::find(v.begin(), v.end(), t) == v.end()) v.push_back(t);
      }
    REQUIRE(v.size() == 12, "pattern orbit has %zu members", v.size());
    std::set<u32> s[3];
    for (int g : ROTS) { int ax = axisOfSet(SXI[g](AX[2])); REQUIRE(ax >= 0, "axis"); for (u32 p : v) s[ax].insert(SXI[g](p)); }
    for (int a = 0; a < 3; a++) { P12[a].assign(s[a].begin(), s[a].end()); REQUIRE(P12[a].size() == 12, "P12 on axis %d", a); }
    for (u32 p : v) REQUIRE(inP12(2, p), "P12 on z");
  }
  // LOW: orbit of a wing place under outer turns of x and y and outer half turns of z
  {
    u32 o = 1u, prev = 0;
    while (o != prev) {
      prev = o;
      for (auto& m : MV) if (m.b.lo == m.b.hi && m.cost == 1 && (m.b.ax != 2 || m.b.t == 2)) o |= imageSlow(m.a.w, o);
    }
    REQUIRE(__builtin_popcount(o) == 12, "LOW has %d places", __builtin_popcount(o));
    LOWW = o;
  }
  for (int i = 0; i < 24; i++) { Pt q = WIN[i]; for (int a = 0; a < 3; a++) if (abs(q.x[a]) == 1) q.x[a] = -q.x[a]; PARTN[i] = winIdx(q); }
  for (int i = 0; i < 24; i++) REQUIRE((LOWW >> i & 1) != (LOWW >> PARTN[i] & 1), "an edge has both wings in one class");
}
static std::string uname(int u) {  // name of a unit move, e.g. x0-1^2
  const Block& b = MV[UNIT[u]].b;
  char s[16];
  snprintf(s, sizeof s, "%c%d-%d^%d", "xyz"[b.ax], b.lo, b.hi, b.t);
  return s;
}
