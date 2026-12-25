// geo.h -- geometry of the 4x4x4 for the SSTM 51 review.  Written for this review; nothing here is taken from ../up4.h or from the code of
// ../sstm52_review (geotest.cpp compares the result with both).
//
// The cube is 96 stickers.  A sticker is (cubie, direction): cubie coordinates (x,y,z) in 0..3, x = L..R, y = D..U, z = B..F; direction
// d = 2*axis + (1 on the positive side).  A unit move turns ONE layer about one axis by 1, 2 or 3 quarter turns (right-handed): 36 moves, each
// costs 1 in SSTM.  Everything below is read off the sticker permutations:
//   centre spots 0..23 : spot 4*d + ..., so the two faces of axis a are bits 8a .. 8a+7 (negative face first);
//   wing places  0..23 : numbered so that LOW = 0..11, HIGH = 12..23 and the two wings of one edge are k and k+12;
//   corner places 0..7.
// LOW is the orbit of the wing place (0,1,3) under the merged stage 3 moves H2 (half turns of every layer, quarter turns of the four outer
// layers of the x and y axes); the special pair of colours then lives on the z axis.
#pragma once
#include <mach/mach.h>
#include <sys/mman.h>
#include <unistd.h>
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
#include <tuple>
#include <unordered_map>
#include <vector>
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
using std::string;
using std::vector;

// ---------------------------------------------------------------------------------------------- errors, time, memory cap, threads
[[noreturn]] static void fail(const char* fmt, ...) {
  va_list a;
  va_start(a, fmt);
  fflush(stdout);
  printf("ERROR: ");
  vprintf(fmt, a);
  printf("\n");
  fflush(stdout);
  va_end(a);
  _exit(1);
}
#define REQ(cond, ...) ((cond) ? (void)0 : fail(__VA_ARGS__))
static const auto START = std::chrono::steady_clock::now();
static double secs() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - START).count(); }
static std::atomic<u64> gPeak(0);
static u64 footprintBytes() {
  task_vm_info_data_t i;
  mach_msg_type_number_t n = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&i, &n) != KERN_SUCCESS) return 0;
  return i.phys_footprint;
}
static void memoryCap(double gb) {  // a watchdog that ends the program above gb gigabytes; more than 7 is refused
  REQ(gb > 0 && gb <= 7.0, "memory cap must be at most 7 GB");
  const u64 lim = (u64)(gb * 1e9);
  std::thread([lim, gb] {
    while (true) {
      const u64 f = footprintBytes();
      if (f > gPeak) gPeak = f;
      if (f > lim) fail("memory footprint %.2f GB is above the cap of %.2f GB", f / 1e9, gb);
      usleep(25000);
    }
  }).detach();
}
static int nThreads() { static const int n = getenv("T51_THREADS") ? atoi(getenv("T51_THREADS")) : 6; return n; }
template <class F> static void parallel(size_t n, size_t grain, F fn) {  // fn(index, thread)
  std::atomic<size_t> at(0);
  vector<std::thread> v;
  for (int t = 0; t < nThreads(); t++) v.emplace_back([&, t] {
    for (size_t a; (a = at.fetch_add(grain)) < n;) for (size_t i = a; i < std::min(n, a + grain); i++) fn(i, t);
  });
  for (auto& x : v) x.join();
}

// ---------------------------------------------------------------------------------------------- the sticker cube
struct Vec { int v[3]; bool operator<(const Vec& o) const { return std::tie(v[0], v[1], v[2]) < std::tie(o.v[0], o.v[1], o.v[2]); } bool operator==(const Vec& o) const { return v[0] == o.v[0] && v[1] == o.v[1] && v[2] == o.v[2]; } };
struct Stk { Vec c; int d; };  // cubie, direction
static Stk STK[96];
static int stkId(const Vec& c, int d) { const int a = d / 2; return 16 * d + 4 * c.v[(a + 1) % 3] + c.v[(a + 2) % 3]; }
static bool isOuter(int x) { return x == 0 || x == 3; }

// signed permutation of the axes about the centre of the cube: new[i] = sgn[i] * old[from[i]] (coordinates 2v-3)
struct Lin { int from[3], sgn[3]; };
static Vec linV(const Lin& L, const Vec& c) { Vec r; for (int i = 0; i < 3; i++) { int x = 2 * c.v[L.from[i]] - 3; r.v[i] = (L.sgn[i] * x + 3) / 2; } return r; }
static int linD(const Lin& L, int d) { for (int i = 0; i < 3; i++) if (L.from[i] == d / 2) return 2 * i + ((d & 1) ^ (L.sgn[i] < 0)); fail("direction"); }
static int linDet(const Lin& L) { int inv = 0; for (int i = 0; i < 3; i++) for (int j = 0; j < i; j++) inv ^= L.from[j] > L.from[i]; return (inv ? -1 : 1) * L.sgn[0] * L.sgn[1] * L.sgn[2]; }
static Lin quarter(int a, int t) {  // right-handed: e_b -> e_c, e_c -> -e_b with b = a+1, c = a+2
  const int b = (a + 1) % 3, c = (a + 2) % 3;
  Lin L;
  for (int i = 0; i < 3; i++) L.from[i] = i, L.sgn[i] = 1;
  if (t == 1) L.from[b] = c, L.sgn[b] = -1, L.from[c] = b, L.sgn[c] = 1;
  if (t == 2) L.sgn[b] = L.sgn[c] = -1;
  if (t == 3) L.from[b] = c, L.sgn[b] = 1, L.from[c] = b, L.sgn[c] = -1;
  return L;
}
struct Act {          // where the content of each place goes
  u8 x[24], w[24], k[8];
  int wodd, kodd;     // parity on the wing places, on the corner places
  u8 st[96];
};
struct Mv : Act { int ax, lay, t; };   // unit move number 12*ax + 3*lay + t - 1
struct Sy : Act { Lin L; int det; };   // cube symmetry
static Mv MV[36];
static Sy SG[48];
static int spotOfStk[96], stkOfSpot[24], placeOfCubie[64], cornerOfCubie[64];
static Vec wingCubie[24], cornerCubie[8];
static int cub(const Vec& c) { return c.v[0] * 16 + c.v[1] * 4 + c.v[2]; }
static int permParity(const u8* p, int n) { int s = 0; vector<char> seen(n, 0); for (int i = 0; i < n; i++) if (!seen[i]) { int l = 0; for (int j = i; !seen[j]; j = p[j]) seen[j] = 1, l++; s ^= (l - 1) & 1; } return s; }

// ---------------------------------------------------------------------------------------------- sets of places
static const u32 FULL24 = 0xffffffu, LOW = 0xfffu, HIGH = 0xfff000u;
struct SetMap {  // image of a 24-bit set under a place map
  u32 a[4096], b[4096];
  SetMap() {}
  explicit SetMap(const u8* p) { make(p); }
  void make(const u8* p) {
    a[0] = b[0] = 0;
    for (int i = 0; i < 12; i++) for (int v = 0; v < 1 << i; v++) a[v | 1 << i] = a[v] | 1u << p[i], b[v | 1 << i] = b[v] | 1u << p[12 + i];
  }
  inline u32 operator()(u32 s) const { return a[s & 4095] | b[s >> 12]; }
};
static SetMap MX[36], MW[36], MWinv[36], SX[48], SW[48];  // unit moves and symmetries on spots and wing places
static int symInv[48], moveInv[36];
static int CONJ[48][36];  // CONJ[g][u] = the unit move v with  g after u  =  v after g
static inline u32 axisMask(int a) { return 0xffu << (8 * a); }
static inline int axisOf(u32 m) { return m == axisMask(0) ? 0 : m == axisMask(1) ? 1 : m == axisMask(2) ? 2 : -1; }
static bool h2Unit(const Mv& m) { return m.t == 2 || (isOuter(m.lay) && m.ax != 2); }  // unit moves of merged stage 3
static vector<u32> P12z;        // patterns of one colour on the z axis: orbit of the solved face under H2
static vector<u32> P12ax[3];    // the same patterns carried to each axis
static u32 LOWax[3];            // LOW as seen from each axis (a set or its complement)
static int toZ[3];              // a rotation that takes axis a to z
static inline u32 gather(u32 v, u32 mask) { u32 r = 0; int k = 0; for (u32 m = mask; m; m &= m - 1) r |= (v >> __builtin_ctz(m) & 1u) << k++; return r; }
static inline u32 scatter(u32 v, u32 mask) { u32 r = 0; for (u32 m = mask; m; m &= m - 1, v >>= 1) if (v & 1) r |= m & -m; return r; }
static bool inVec(const vector<u32>& v, u32 x) { for (u32 y : v) if (x == y) return true; return false; }

template <class F> static void fillAct(Act& A, F image) {  // image(sticker) = sticker
  for (int s = 0; s < 96; s++) A.st[s] = image(s);
  for (int i = 0; i < 24; i++) { const int t = spotOfStk[A.st[stkOfSpot[i]]]; REQ(t >= 0, "a centre leaves the centre spots"); A.x[i] = t; }
  for (int i = 0; i < 96; i++) {
    const Stk &a = STK[i], &b = STK[A.st[i]];
    const int p = placeOfCubie[cub(a.c)], q = placeOfCubie[cub(b.c)], k = cornerOfCubie[cub(a.c)], l = cornerOfCubie[cub(b.c)];
    REQ((p >= 0) == (q >= 0) && (k >= 0) == (l >= 0), "piece kinds are mixed");
    if (p >= 0) A.w[p] = q;
    if (k >= 0) A.k[k] = l;
  }
  A.wodd = permParity(A.w, 24), A.kodd = permParity(A.k, 8);
}
static void buildGeo() {
  static bool done = false;
  if (done) return;
  done = true;
  // stickers
  int nSt = 0;
  for (int i = 0; i < 64; i++) placeOfCubie[i] = cornerOfCubie[i] = -1;
  for (int x = 0; x < 4; x++) for (int y = 0; y < 4; y++) for (int z = 0; z < 4; z++) for (int d = 0; d < 6; d++) {
    Vec c{{x, y, z}};
    if (c.v[d / 2] != (d & 1 ? 3 : 0)) continue;
    STK[stkId(c, d)] = {c, d}, nSt++;
  }
  REQ(nSt == 96, "stickers");
  auto turnImage = [&](int a, int l, int t) { const Lin L = quarter(a, t); return [=](int s) { const Stk& k = STK[s]; return k.c.v[a] == l ? stkId(linV(L, k.c), linD(L, k.d)) : s; }; };
  // centre spots
  for (int s = 0, n = 0; s < 96; s++) {
    const Stk& k = STK[s];
    const int o = isOuter(k.c.v[0]) + isOuter(k.c.v[1]) + isOuter(k.c.v[2]);
    spotOfStk[s] = -1;
    if (o == 1) REQ(n / 4 == k.d, "spot order"), stkOfSpot[n] = s, spotOfStk[s] = n++;
  }
  // wing places: LOW by closure of one cubie under H2, then the mates in the same order
  std::set<Vec> orb{Vec{{0, 1, 3}}};
  vector<Vec> todo(orb.begin(), orb.end());
  for (size_t i = 0; i < todo.size(); i++) for (int a = 0; a < 3; a++) for (int l = 0; l < 4; l++) for (int t = 1; t < 4; t++) {
    if (!(t == 2 || (isOuter(l) && a != 2)) || todo[i].v[a] != l) continue;
    const Vec r = linV(quarter(a, t), todo[i]);
    if (orb.insert(r).second) todo.push_back(r);
  }
  REQ(orb.size() == 12, "the H2 orbit of a wing has %zu places", orb.size());
  int n = 0;
  for (const Vec& c : orb) {
    Vec m = c;
    for (int i = 0; i < 3; i++) if (!isOuter(c.v[i])) m.v[i] = 3 - c.v[i];
    REQ(!orb.count(m), "LOW holds both wings of an edge");
    wingCubie[n] = c, wingCubie[n + 12] = m;
    placeOfCubie[cub(c)] = n, placeOfCubie[cub(m)] = n + 12;
    n++;
  }
  n = 0;
  for (int x = 0; x < 4; x += 3) for (int y = 0; y < 4; y += 3) for (int z = 0; z < 4; z += 3) cornerCubie[n] = Vec{{x, y, z}}, cornerOfCubie[cub(cornerCubie[n])] = n, n++;
  // moves
  for (int a = 0; a < 3; a++) for (int l = 0; l < 4; l++) for (int t = 1; t < 4; t++) {
    Mv& m = MV[12 * a + 3 * l + t - 1];
    m.ax = a, m.lay = l, m.t = t;
    fillAct(m, turnImage(a, l, t));
    REQ(m.wodd == (t != 2 && !isOuter(l)), "wing parity of a layer turn");
    moveInv[12 * a + 3 * l + t - 1] = 12 * a + 3 * l + (4 - t) - 1;
  }
  // symmetries
  n = 0;
  int pm[3] = {0, 1, 2};
  do for (int s = 0; s < 8; s++) {
    Sy& g = SG[n++];
    for (int i = 0; i < 3; i++) g.L.from[i] = pm[i], g.L.sgn[i] = s >> i & 1 ? -1 : 1;
    g.det = linDet(g.L);
    const Lin L = g.L;
    fillAct(g, [&](int st) { return stkId(linV(L, STK[st].c), linD(L, STK[st].d)); });
  } while (std::next_permutation(pm, pm + 3));
  REQ(n == 48, "symmetries");
  for (int u = 0; u < 36; u++) MX[u].make(MV[u].x), MW[u].make(MV[u].w), MWinv[u].make(MV[moveInv[u]].w);
  for (int u = 0; u < 36; u++) for (int i = 0; i < 24; i++) REQ(MV[moveInv[u]].w[MV[u].w[i]] == i && MV[moveInv[u]].x[MV[u].x[i]] == i, "inverse move");
  for (int g = 0; g < 48; g++) SX[g].make(SG[g].x), SW[g].make(SG[g].w);
  for (int g = 0; g < 48; g++) {
    symInv[g] = -1;
    for (int h = 0; h < 48; h++) { bool id = true; for (int s = 0; s < 96; s++) id &= SG[h].st[SG[g].st[s]] == s; if (id) symInv[g] = h; }
    REQ(symInv[g] >= 0, "inverse symmetry");
    for (int u = 0; u < 36; u++) {
      int found = 0;
      for (int v = 0; v < 36; v++) { bool ok = true; for (int s = 0; s < 96 && ok; s++) ok = SG[g].st[MV[u].st[s]] == MV[v].st[SG[g].st[s]]; if (ok) CONJ[g][u] = v, found++; }
      REQ(found == 1, "a symmetry does not permute the unit moves");
    }
  }
  // patterns of the special pair: orbit of the negative z face under H2
  P12z = {0x0f0000u};
  for (size_t i = 0; i < P12z.size(); i++) for (int u = 0; u < 36; u++) if (h2Unit(MV[u])) { const u32 q = MX[u](P12z[i]); REQ(!(q & ~axisMask(2)), "H2 moves the z spots away"); if (!inVec(P12z, q)) P12z.push_back(q); }
  std::sort(P12z.begin(), P12z.end());
  REQ(P12z.size() == 12, "%zu patterns", P12z.size());
  for (int g = 0; g < 48; g++) {
    const int a = axisOf(SX[g](axisMask(2)));
    REQ(a >= 0, "axes");
    for (u32 q : P12z) { const u32 r = SX[g](q); if (!inVec(P12ax[a], r)) P12ax[a].push_back(r); }
    const u32 l = SW[g](LOW);
    if (!LOWax[a]) LOWax[a] = l;
    REQ(l == LOWax[a] || l == (FULL24 ^ LOWax[a]), "LOW of an axis is not well defined");
  }
  for (int a = 0; a < 3; a++) {
    std::sort(P12ax[a].begin(), P12ax[a].end());
    REQ(P12ax[a].size() == 12, "patterns of axis %d", a);
    toZ[a] = -1;
    for (int g = 0; g < 48; g++) if (SG[g].det == 1 && SX[g](axisMask(a)) == axisMask(2) && toZ[a] < 0) toZ[a] = g;
    REQ(toZ[a] >= 0, "rotation to z");
  }
  REQ(P12ax[2] == P12z && (LOWax[2] == LOW || LOWax[2] == HIGH), "z axis data");
}

// ---------------------------------------------------------------------------------------------- pairings and legal labellings
// The wings form 12 pairs (home places k and k+12).  A pairing M of the 24 places says where the pairs are now.  Calling one wing of each pair
// "low" gives a 12-set S (one place of each pair).  If the pairs are numbered so that pair k has its low wing at s_k and the other at t_k,
// sgn(M,S) is the parity of the place permutation k -> s_k, k+12 -> t_k.  Renumbering the pairs multiplies by an even permutation (the same
// permutation twice), exchanging the two names of one pair by a transposition.  The cube's own names give the wing parity p; so the names that
// differ from them in an even number of pairs are exactly those with sgn(M,S) = p: 2048 of the 4096.
static int sgnMS(const u8* s, const u8* t) { u8 p[24]; for (int k = 0; k < 12; k++) p[k] = s[k], p[k + 12] = t[k]; return permParity(p, 24); }
