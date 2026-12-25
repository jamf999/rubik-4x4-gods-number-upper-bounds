// geom.h -- the reviewer's own 4x4x4 for the zg8 review.  Everything is derived from the 96 coloured stickers and integer rotations; nothing is
// taken from ../up4.h or from another review (check_geom.cpp compares the result with both).
//
// Axes: 0 = x (L -, R +), 1 = y (D -, U +), 2 = z (B -, F +).  Layers 0..3 from the negative to the positive side.  t quarter turns, right-handed
// about the positive axis.  A permutation g sends the content of place i to place g[i].
//
// BLOCK TURNS: layers lo..hi (hi - lo <= 1) of one axis, t = 1, 2, 3: 63 of them, each costs 1 in BTM (a turn of three layers is a turn of the
// fourth one plus a turn of the whole cube).  COMPOUNDS 63..66: outer layers 0 and 3 of x or y both turned by t = 1 or 3; that is the block turn
// (1..2, 4-t) followed by a turn of the whole cube by t, so it costs 1 as well.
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
#include <memory>
#include <mutex>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <vector>

namespace zr {
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
using std::string;
using std::vector;

//---------------------------------------------------------------------------------------------- failure, clock, memory cap, threads
[[noreturn]] static void fail(const char* f, ...) {
  va_list a;
  va_start(a, f);
  fflush(stdout);
  printf("\nFAIL: ");
  vprintf(f, a);
  printf("\n");
  fflush(stdout);
  va_end(a);
  _Exit(1);
}
#define REQ(c, ...) ((c) ? (void)0 : zr::fail(__VA_ARGS__))
static const auto CLOCK0 = std::chrono::steady_clock::now();
static double secs() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - CLOCK0).count(); }
static u64 footprintBytes() {
  task_vm_info_data_t v;
  mach_msg_type_number_t n = TASK_VM_INFO_COUNT;
  return task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&v, &n) == KERN_SUCCESS ? v.phys_footprint : 0;
}
static std::atomic<u64> peakBytes(0);
static u64 memCap = 1900000000ull;
static void capMemory(double gb) {  // the program ends itself above the cap; ZR_CAP_GB overrides, never above 7
  if (const char* e = getenv("ZR_CAP_GB")) gb = atof(e);
  REQ(gb > 0 && gb <= 7.0, "memory cap %.2f GB refused (at most 7)", gb);
  memCap = (u64)(gb * 1e9);
  std::thread([] {
    for (;;) {
      u64 m = footprintBytes(), p = peakBytes;
      while (m > p && !peakBytes.compare_exchange_weak(p, m)) {}
      if (m > memCap) fail("memory %.2f GB is above the cap of %.2f GB", m / 1e9, memCap / 1e9);
      std::this_thread::sleep_for(std::chrono::milliseconds(50));
    }
  }).detach();
}
static int nThreads() {
  static const int n = getenv("ZR_THREADS") ? atoi(getenv("ZR_THREADS")) : 4;
  return n;
}
template<class F> static void parFor(size_t N, size_t chunk, F f) {  // f(i, thread)
  std::atomic<size_t> next(0);
  vector<std::thread> th;
  for (int t = 0; t < nThreads(); t++)
    th.emplace_back([&, t] {
      for (;;) {
        size_t a = next.fetch_add(chunk);
        if (a >= N) return;
        for (size_t i = a, e = std::min(N, a + chunk); i < e; i++) f(i, t);
      }
    });
  for (auto& x : th) x.join();
}

//---------------------------------------------------------------------------------------------- places
typedef std::array<int, 3> V3;
typedef std::array<u8, 24> P24;
struct Stk {
  V3 p, n;
  bool operator<(const Stk& o) const { return p != o.p ? p < o.p : n < o.n; }
};
static V3 quarter(V3 v, int ax, int t) {
  const int i = (ax + 1) % 3, j = (ax + 2) % 3;
  for (int k = 0; k < (t & 3); k++) {
    int a = v[i], b = v[j];
    v[i] = -b, v[j] = a;
  }
  return v;
}
struct Move {
  int ax, lo, hi, t;  // compounds: lo = 0, hi = 3
  bool comp;
  P24 c, w;                   // centre spots, wing places
  std::array<u8, 8> k;        // corner places
  std::array<u8, 96> s;       // stickers
  int odd, kodd;              // parity on the wings, on the corners
};
struct Sym {
  int m[3][3], det;
  P24 c, w;
  std::array<u8, 8> k;
  std::array<u8, 96> s;
};
struct SetMap {  // image of a set of 24 places
  u32 t[3][256];
  SetMap() {}
  explicit SetMap(const P24& p) {
    for (int b = 0; b < 3; b++)
      for (int v = 0; v < 256; v++) {
        u32 r = 0;
        for (int i = 0; i < 8; i++)
          if (v >> i & 1) r |= 1u << p[8 * b + i];
        t[b][v] = r;
      }
  }
  u32 operator()(u32 s) const { return t[0][s & 255] | t[1][s >> 8 & 255] | t[2][s >> 16 & 255]; }
};
static const u32 FULL = 0xffffff;
static P24 then(const P24& a, const P24& b) {  // first a, then b
  P24 r;
  for (int i = 0; i < 24; i++) r[i] = b[a[i]];
  return r;
}
static P24 inverse(const P24& a) {
  P24 r;
  for (int i = 0; i < 24; i++) r[a[i]] = i;
  return r;
}
template<class A> static int permParity(const A& p, int n) {
  u32 seen = 0;
  int s = 0;
  for (int i = 0; i < n; i++) {
    int l = 0;
    for (int j = i; !(seen >> j & 1); j = p[j]) seen |= 1u << j, l++;
    if (l) s ^= (l - 1) & 1;
  }
  return s;
}

// centre spots: 0..3 B, 4..7 F, 8..11 L, 12..15 R, 16..19 D, 20..23 U.   wing places: 0..11 LOW, i + 12 = the other wing place of the edge of i.
static const u32 ZS = 0x0000ff, XS = 0x00ff00, YS = 0xff0000, SIDE = XS | YS, LOWW = 0x000fff, HIGHW = 0xfff000;
static vector<Stk> STK;            // 96 stickers
static vector<int> CEN;            // sticker of a centre spot
static vector<V3> WING, CORN;      // cubie of a wing place / corner place
static int stkIdx(const V3& p, const V3& n) {
  static std::map<Stk, int> M;
  if (M.empty())
    for (size_t i = 0; i < STK.size(); i++) M[STK[i]] = i;
  auto it = M.find(Stk{p, n});
  REQ(it != M.end(), "no such sticker");
  return it->second;
}
static vector<Move> MV;  // 63 block turns, then 4 compounds
static vector<Sym> SYMS;   // 48 cube symmetries
static vector<SetMap> MVC, MVW, SYC, SYW;
static int SYINV[48];
static vector<int> MV2;    // the 47 stage 2 moves
static vector<int> MV3;    // the 33 moves of merged stage 3
static vector<int> SYZ;    // the 16 symmetries that keep the z axis
static vector<u32> P12;    // the 12 patterns of one colour on the F/B spots, as sets of spots (8 bits)
static int blockId(int ax, int lo, int hi, int t) {
  for (size_t i = 0; i < 63; i++)
    if (MV[i].ax == ax && MV[i].lo == lo && MV[i].hi == hi && MV[i].t == t) return i;
  fail("no such block turn");
}
static bool isStage3Block(const Move& m) {  // from ../stages.cpp, H2: every half turn; L, R, D, U alone also by quarters
  return !m.comp && (m.t == 2 || (m.lo == m.hi && (m.lo == 0 || m.lo == 3) && m.ax != 2));
}
static void fillFromStickers(const std::array<u8, 96>& s, P24& c, P24& w, std::array<u8, 8>& k) {
  for (int i = 0; i < 24; i++) {
    int j = s[CEN[i]];
    int r = -1;
    for (int q = 0; q < 24; q++)
      if (CEN[q] == j) r = q;
    REQ(r >= 0, "a centre sticker leaves the centres");
    c[i] = r;
  }
  auto cubie = [&](const V3& p, const vector<V3>& L) {  // image of a cubie: all its stickers go to the stickers of one cubie
    V3 q{};
    bool first = true;
    for (int i = 0; i < 96; i++)
      if (STK[i].p == p) {
        const V3& r = STK[s[i]].p;
        REQ(first || r == q, "a cubie is torn apart");
        q = r, first = false;
      }
    for (size_t i = 0; i < L.size(); i++)
      if (L[i] == q) return (int)i;
    fail("cubie image");
  };
  for (int i = 0; i < 24; i++) w[i] = cubie(WING[i], WING);
  for (int i = 0; i < 8; i++) k[i] = cubie(CORN[i], CORN);
}
static void buildGeometry() {
  const int co[4] = {-3, -1, 1, 3};
  for (int ax = 0; ax < 3; ax++)
    for (int s : {-1, 1})
      for (int a : co)
        for (int b : co) {
          V3 p{}, n{};
          p[ax] = 3 * s, n[ax] = s, p[(ax + 1) % 3] = a, p[(ax + 2) % 3] = b;
          STK.push_back({p, n});
        }
  REQ(STK.size() == 96, "stickers");
  auto kind = [](const V3& p) { return (abs(p[0]) == 3) + (abs(p[1]) == 3) + (abs(p[2]) == 3); };
  for (int ax : {2, 0, 1})
    for (int s : {-1, 1})
      for (int i = 0; i < 96; i++)
        if (kind(STK[i].p) == 1 && STK[i].n[ax] == s) CEN.push_back(i);
  REQ(CEN.size() == 24, "centre spots");
  vector<V3> w0;
  for (int x : co)
    for (int y : co)
      for (int z : co) {
        V3 p{x, y, z};
        if (kind(p) == 2) w0.push_back(p);
        if (kind(p) == 3) CORN.push_back(p);
      }
  REQ(w0.size() == 24 && CORN.size() == 8, "wings and corners");
  // LOW = one orbit of wing places under the block turns of stage 3
  auto layerOf = [](const V3& p, int ax) { return (p[ax] + 3) / 2; };
  std::set<V3> low{w0[0]};
  for (bool grow = true; grow;) {
    grow = false;
    for (int ax = 0; ax < 3; ax++)
      for (int l = 0; l < 4; l++)
        for (int t = 1; t < 4; t++) {
          if (!(t == 2 || (ax != 2 && (l == 0 || l == 3)))) continue;
          for (V3 p : vector<V3>(low.begin(), low.end()))
            if (layerOf(p, ax) == l && low.insert(quarter(p, ax, t)).second) grow = true;
        }
  }
  REQ(low.size() == 12, "LOW has %zu places", low.size());
  auto mate = [](V3 p) {
    for (int a = 0; a < 3; a++)
      if (abs(p[a]) == 1) p[a] = -p[a];
    return p;
  };
  for (auto& p : low) WING.push_back(p);
  for (auto& p : low) {
    REQ(!low.count(mate(p)), "both wing places of an edge are LOW");
    WING.push_back(mate(p));
  }
  // block turns
  auto addMove = [&](int ax, int lo, int hi, int t, bool comp) {
    Move m;
    m.ax = ax, m.lo = lo, m.hi = hi, m.t = t, m.comp = comp;
    for (int i = 0; i < 96; i++) {
      const int l = layerOf(STK[i].p, ax);
      const bool turns = comp ? (l == 0 || l == 3) : (l >= lo && l <= hi);
      m.s[i] = turns ? stkIdx(quarter(STK[i].p, ax, t), quarter(STK[i].n, ax, t)) : i;
    }
    fillFromStickers(m.s, m.c, m.w, m.k);
    m.odd = permParity(m.w, 24), m.kodd = permParity(m.k, 8);
    MV.push_back(m);
  };
  for (int ax = 0; ax < 3; ax++)
    for (int lo = 0; lo < 4; lo++)
      for (int hi = lo; hi <= std::min(3, lo + 1); hi++)
        for (int t = 1; t < 4; t++) addMove(ax, lo, hi, t, false);
  REQ(MV.size() == 63, "63 block turns");
  for (int ax = 0; ax < 2; ax++)
    for (int t = 1; t < 4; t += 2) addMove(ax, 0, 3, t, true);
  // symmetries
  int ord[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
  for (auto& o : ord)
    for (int s = 0; s < 8; s++) {
      Sym y;
      memset(y.m, 0, sizeof y.m);
      for (int i = 0; i < 3; i++) y.m[i][o[i]] = s >> i & 1 ? -1 : 1;
      auto& m = y.m;
      y.det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
      auto ap = [&](const V3& v) { return V3{m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2], m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2], m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2]}; };
      for (int i = 0; i < 96; i++) y.s[i] = stkIdx(ap(STK[i].p), ap(STK[i].n));
      fillFromStickers(y.s, y.c, y.w, y.k);
      REQ(permParity(y.w, 24) == 0, "a cube symmetry is odd on the wing places");
      SYMS.push_back(y);
    }
  for (int g = 0; g < 48; g++) {
    SYINV[g] = -1;
    for (int h = 0; h < 48; h++) {
      bool id = true;
      for (int i = 0; i < 96 && id; i++) id = SYMS[h].s[SYMS[g].s[i]] == i;
      if (id) SYINV[g] = h;
    }
    REQ(SYINV[g] >= 0, "inverse symmetry");
  }
  // compound = inner block turned 4-t, then the whole cube turned t: on all 96 stickers
  for (int i = 63; i < 67; i++) {
    const Move &q = MV[i], &in = MV[blockId(q.ax, 1, 2, 4 - q.t)];
    int hits = 0;
    for (auto& y : SYMS) {
      if (y.det != 1) continue;
      bool eq = true;
      for (int j = 0; j < 96 && eq; j++) eq = y.s[in.s[j]] == q.s[j];
      if (!eq) continue;
      hits++;
      for (int j = 0; j < 96; j++) REQ(y.s[j] == stkIdx(quarter(STK[j].p, q.ax, q.t), quarter(STK[j].n, q.ax, q.t)), "the regrip of a compound");
    }
    REQ(hits == 1, "a compound is not one block turn and one turn of the cube");
  }
  for (auto& m : MV) MVC.push_back(SetMap(m.c)), MVW.push_back(SetMap(m.w));
  for (auto& y : SYMS) SYC.push_back(SetMap(y.c)), SYW.push_back(SetMap(y.w));
  for (int i = 0; i < 67; i++) {
    if (MVC[i](ZS) == ZS) MV2.push_back(i);
    if (isStage3Block(MV[i]) || MV[i].comp) MV3.push_back(i);
  }
  for (int g = 0; g < 48; g++)
    if (SYC[g](ZS) == ZS) SYZ.push_back(g);
  REQ(MV2.size() == 47 && MV3.size() == 33 && SYZ.size() == 16, "stage 2 has %zu moves, stage 3 %zu, z axis %zu symmetries", MV2.size(), MV3.size(), SYZ.size());
  // the 12 patterns: orbit of one face under the block turns of stage 3
  P12 = {0x0f};
  for (size_t i = 0; i < P12.size(); i++)
    for (int m : MV3) {
      u32 q = MVC[m](P12[i]);
      REQ(!(q & ~ZS), "a stage 3 move takes an F/B spot away");
      if (std::find(P12.begin(), P12.end(), q) == P12.end()) P12.push_back(q);
    }
  std::sort(P12.begin(), P12.end());
  REQ(P12.size() == 12, "%zu patterns", P12.size());
  for (int m : MV3) REQ(MVW[m](LOWW) == LOWW, "a stage 3 move breaks LOW");
}
static bool isP12(u32 f) { return std::binary_search(P12.begin(), P12.end(), f); }
static string moveName(const Move& m) {
  char b[40];
  if (m.comp) snprintf(b, sizeof b, "%c03%c", "xyz"[m.ax], " +2-"[m.t]);
  else if (m.lo == m.hi) snprintf(b, sizeof b, "%c%d%c", "xyz"[m.ax], m.lo, " +2-"[m.t]);
  else snprintf(b, sizeof b, "%c%d%d%c", "xyz"[m.ax], m.lo, m.hi, " +2-"[m.t]);
  return b;
}
// Sign of a labelled pairing: home place i (low wing of edge i) -> s[i], home place i + 12 (its high wing) -> t[i].
static int labelSign(const u8* s, const u8* t) {
  u8 p[24];
  for (int i = 0; i < 12; i++) p[i] = s[i], p[i + 12] = t[i];
  return permParity(p, 24);
}
}  // namespace zr
