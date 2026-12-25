// st3.cpp -- the reviewer's own solver for merged stage 3 (OBTM), used by replay.py; it only proposes moves, replay.py checks them.
//
//   st3 < starts > words
// Input line:   id m0..m23 y x z t      m = place of the other wing of the edge;  y, x, z = masks (24 bits) of the U, R, F coloured centre spots
//                                       t = corner parity + parity of (LOW place -> home edge of its wing)
// Output line:  id length : m ax lo hi t ...
// Moves: L R D U any turn, F2 B2, and the six wide half turns (20 moves of cost 1).  Goals: all wings joined, every face one colour, colour
// scheme a rotation of the solved one (4 of 8 choices), t = 0.  Ball of radius 7 around the goals (exact) and its next layer in a filter whose
// hits are checked by one more move; then words of up to 8 moves: total <= 16.
#include "geom.h"
struct Mv { int mv; u8 gl[12], gh[12]; u8 ty[70], tx[70], tz[70]; int dt; };
static std::vector<Mv> G;
static std::vector<int> LOWP, HIGHP;
static std::vector<int> P8;     // 4-subsets of 8
static int I8[256];
static u32 AXM[3];
static const int RADIUS = 7;
struct St { u8 f[12]; u8 y, x, z, t; };
static inline u64 pack(const St& s) { u64 k = 0; for (int i = 0; i < 11; i++) k = k << 4 | s.f[i]; return ((k << 7 | s.y) << 7 | s.x) << 5 | (u64)(s.t << 4) | 0; }
static u8 Z12[70];  // pattern on z: number within P12
static std::vector<int> Z12L;
static inline u64 keyOf(const St& s) { return pack(s) | Z12[s.z]; }
static inline St apply(const St& s, const Mv& m) {
  St r;
  for (int i = 0; i < 12; i++) r.f[m.gl[i]] = m.gh[s.f[i]];
  r.y = m.ty[s.y], r.x = m.tx[s.x], r.z = m.tz[s.z], r.t = s.t ^ m.dt;
  return r;
}
static St unpack(u64 k) {
  St s;
  s.z = Z12L[k & 15], s.t = k >> 4 & 1, k >>= 5, s.x = k & 127, k >>= 7, s.y = k & 127, k >>= 7;
  int left = 66;
  for (int i = 10; i >= 0; i--) s.f[i] = k & 15, left -= s.f[i], k >>= 4;
  s.f[11] = left;
  return s;
}
static std::vector<u64> H;
static u64 HM;
static u64 mix(u64 k) { k ^= k >> 31; k *= 0x9E3779B97F4A7C15ull; k ^= k >> 29; return k; }
static bool put(u64 k) { for (u64 h = mix(k) & HM;; h = (h + 1) & HM) { if (H[h] == ~0ull) { H[h] = k; return true; } if (H[h] == k) return false; } }
static std::vector<u64> BL;  // filter for layer 8: 2^25 words, two bits per state
static void setBL(u64 k) { u64 h = mix(k ^ 0x5bd1e995); __atomic_fetch_or(&BL[h >> 39], 1ull << (h & 63) | 1ull << (h >> 6 & 63), __ATOMIC_RELAXED); }
static bool inBL(u64 k) { u64 h = mix(k ^ 0x5bd1e995), b = 1ull << (h & 63) | 1ull << (h >> 6 & 63); return (BL[h >> 39] & b) == b; }
static bool has(u64 k) { for (u64 h = mix(k) & HM;; h = (h + 1) & HM) { if (H[h] == ~0ull) return false; if (H[h] == k) return true; } }
int main() {
  memCap(1.9);
  geomInit();
  for (int i = 0; i < 24; i++) (LOWW >> i & 1 ? LOWP : HIGHP).push_back(i);
  auto li = [&](int p) { return int(std::find(LOWP.begin(), LOWP.end(), p) - LOWP.begin()); };
  auto hi = [&](int p) { return int(std::find(HIGHP.begin(), HIGHP.end(), p) - HIGHP.begin()); };
  memset(I8, -1, sizeof I8);
  for (int m = 0; m < 256; m++) if (__builtin_popcount(m) == 4) I8[m] = P8.size(), P8.push_back(m);
  for (int a = 0; a < 3; a++) AXM[a] = AX[a];
  memset(Z12, 255, sizeof Z12);
  for (u32 m : P12[2]) { int i = I8[gather(m, AX[2])]; Z12[i] = Z12L.size(); Z12L.push_back(i); }
  for (int m = 0; m < 81; m++) {
    const Block& b = MV[m].b;
    bool outer = b.lo == b.hi && (b.lo == 0 || b.lo == 3), wide = (b.lo == 0 && b.hi == 1) || (b.lo == 2 && b.hi == 3);
    if (!((outer && (b.ax != 2 || b.t == 2)) || (wide && b.t == 2))) continue;
    Mv g;
    g.mv = m;
    const Action& A = MV[m].a;
    for (int i = 0; i < 12; i++) g.gl[i] = li(A.w[LOWP[i]]), g.gh[i] = hi(A.w[HIGHP[i]]);
    for (int i = 0; i < 12; i++) REQUIRE(g.gl[i] < 12 && g.gh[i] < 12, "a stage 3 move mixes LOW and HIGH");
    Img c(A.c);
    u8* tt[3] = {g.tx, g.ty, g.tz};
    for (int a = 0; a < 3; a++) { REQUIRE(c(AX[a]) == AX[a], "a stage 3 move mixes the axes"); for (int i = 0; i < 70; i++) tt[a][i] = I8[gather(c(scatter(P8[i], AX[a])), AX[a])]; }
    for (int z : Z12L) REQUIRE(Z12[g.tz[z]] != 255, "a stage 3 move leaves P12");
    // corner parity: the 24 corner stickers move as three copies of the corner permutation (up to twists, which are 3-cycles)
    g.dt = oddPerm(A.k.data(), 24) ^ oddPerm(g.gl, 12);
    G.push_back(g);
  }
  REQUIRE(G.size() == 20, "20 moves, found %zu", G.size());
  H.assign(1ull << 25, ~0ull);
  HM = H.size() - 1;
  auto face = [&](int f, int a) { return I8[gather(FACEM[f], AX[a])]; };
  std::vector<u64> cur, nx;
  std::vector<std::vector<u64>> layers;
  for (int k = 0; k < 8; k++) if (!(__builtin_popcount(k) & 1)) {
    St s;
    for (int i = 0; i < 12; i++) s.f[i] = hi(PARTN[LOWP[i]]);
    s.y = face(k & 1 ? 2 : 3, 1), s.x = face(k & 2 ? 0 : 1, 0), s.z = face(k & 4 ? 4 : 5, 2), s.t = 0;
    REQUIRE(Z12[s.z] != 255, "goal pattern");
    if (put(keyOf(s))) cur.push_back(keyOf(s));
  }
  std::string sizes = std::to_string(cur.size());
  layers.push_back(cur);
  for (int d = 1; d <= RADIUS; d++) {
    nx.clear();
    for (u64 k : cur) { St s = unpack(k); for (auto& g : G) { u64 q = keyOf(apply(s, g)); if (put(q)) nx.push_back(q); } }
    sizes += " " + std::to_string(nx.size());
    if (d < RADIUS) std::sort(nx.begin(), nx.end()), layers.push_back(nx);
    cur.swap(nx);
  }
  BL.assign(1ull << 25, 0);
  parFor(cur.size(), 4096, [&](size_t i, int) { St s = unpack(cur[i]); for (auto& g : G) setBL(keyOf(apply(s, g))); });
  std::vector<u64>().swap(cur), std::vector<u64>().swap(nx);
  fprintf(stderr, "stage 3 ball: %s  (%.0f s, %.2f GB)\n", sizes.c_str(), secs(), memNow() / 1e9);
  std::sort(layers[0].begin(), layers[0].end());
  struct Job { long id; St s; std::vector<int> w; };
  std::vector<Job> J;
  long id;
  while (scanf("%ld", &id) == 1) {
    int mate[24], t;
    u32 y, x, z;
    for (int& m : mate) REQUIRE(scanf("%d", &m) == 1, "input");
    REQUIRE(scanf("%x %x %x %d", &y, &x, &z, &t) == 4, "input");
    St s;
    for (int i = 0; i < 12; i++) { s.f[i] = hi(mate[LOWP[i]]); REQUIRE(s.f[i] < 12, "position %ld: an edge has both wings in LOW", id); }
    REQUIRE(!(y & ~AX[1]) && !(x & ~AX[0]) && !(z & ~AX[2]), "position %ld: centres not on their axes", id);
    s.y = I8[gather(y, AX[1])], s.x = I8[gather(x, AX[0])], s.z = I8[gather(z, AX[2])], s.t = t;
    REQUIRE(Z12[s.z] != 255, "position %ld: F pattern outside P12", id);
    u8 p[12];
    for (int i = 0; i < 12; i++) p[i] = li(PARTN[HIGHP[s.f[i]]]);
    REQUIRE(oddPerm(p, 12) == 0, "position %ld: odd LOW-HIGH bijection", id);
    J.push_back({id, s, {}});
  }
  parFor(J.size(), 1, [&](size_t n, int) {
    std::vector<int>& w = J[n].w;
    bool ok = false;
    auto descend = [&](St r) {  // from a state of the exact ball to a goal
      REQUIRE(has(keyOf(r)), "not in the ball");
      int d = 0;
      while (d < RADIUS && !std::binary_search(layers[d].begin(), layers[d].end(), keyOf(r))) d++;  // d = RADIUS if only in the last layer
      for (; d > 0; d--) { bool f = false; for (size_t j = 0; j < G.size() && !f; j++) { St e = apply(r, G[j]); if (std::binary_search(layers[d - 1].begin(), layers[d - 1].end(), keyOf(e))) r = e, w.push_back(j), f = true; } REQUIRE(f, "stage 3 descent"); }
    };
    std::function<void(const St&, int, int)> rec = [&](const St& q, int left, int last) {
      if (!left) {
        u64 k = keyOf(q);
        if (!inBL(k)) return;
        for (size_t j = 0; j < G.size(); j++) { St e = apply(q, G[j]); if (has(keyOf(e))) { ok = true, w.push_back(j), descend(e); return; } }
        return;
      }
      for (size_t j = 0; j < G.size() && !ok; j++) {
        if (last >= 0) { const Block &a = MV[G[j].mv].b, &b = MV[G[last].mv].b; if (a.ax == b.ax && (a.lo < b.lo || (a.lo == b.lo && a.hi <= b.hi))) continue; }
        w.push_back(j);
        rec(apply(q, G[j]), left - 1, j);
        if (!ok) w.pop_back();
      }
    };
    if (has(keyOf(J[n].s))) ok = true, descend(J[n].s);
    for (int k = 0; k <= 8 && !ok; k++) w.clear(), rec(J[n].s, k, -1);
    REQUIRE(ok && w.size() <= 16, "position %ld: no stage 3 solution within 16", J[n].id);
  });
  for (auto& j : J) {
    printf("%ld %zu :", j.id, j.w.size());
    for (int i : j.w) { const Block& b = MV[G[i].mv].b; printf(" m %d %d %d %d", b.ax, b.lo, b.hi, b.t); }
    printf("\n");
  }
  fprintf(stderr, "st3: %.0f s, peak %.2f GB\n", secs(), memPeak / 1e9);
}
