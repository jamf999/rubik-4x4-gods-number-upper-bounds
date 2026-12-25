// cube3.h -- a two-phase solver for positions of the 4x4x4 that are 3x3x3 positions (centres in a solved scheme, wings of every edge together).
// Only turns of outer layers are used.  Main axis x: phase 2 uses all turns of the two x layers and half turns of the y and z layers.
//   edge flip   : home wing 0..11 of the edge is on a LOW place (0) or on a HIGH place (1); only quarter turns about z change it.
//   corner twist: place of the x sticker in clockwise order around the corner, counted from the x axis (pos.h).
#pragma once
#include "pos.h"
namespace c3 {
static int U18[18], U10[10], g10[18];           // unit moves; index of the phase 2 moves among the 18
static u8 cm[18][8], ctw[18][8], em[18][12], efl[18][12];
static vector<u16> mTw, mFl, mSl, mCp, mEp, mSp;
static vector<u8> pTS, pFS, pTF, pCS, pES;
static int slIx[4096];
static vector<int> slMask;
static vector<int> slEdge, noEdge;              // dedges whose x coordinate is inner / outer
static int edIx[12];
static int rankP(const u8* p, int n) { int r = 0; for (int i = 0; i < n; i++) { int c = 0; for (int j = i + 1; j < n; j++) c += p[j] < p[i]; r = r * (n - i) + c; } return r; }
static void unrankP(int r, u8* p, int n) { int d[12]; for (int i = n - 1; i >= 0; i--) d[i] = r % (n - i), r /= n - i; vector<u8> v; for (int i = 0; i < n; i++) v.push_back(i); for (int i = 0; i < n; i++) p[i] = v[d[i]], v.erase(v.begin() + d[i]); }
template <class F> static vector<u8> bfs(int n, int start, int moves, F f) { vector<u8> d(n, 255); vector<int> q{start}; d[start] = 0; for (size_t i = 0; i < q.size(); i++) for (int m = 0; m < moves; m++) { const int t = f(q[i], m); if (d[t] == 255) d[t] = d[q[i]] + 1, q.push_back(t); } REQ((int)q.size() == n, "3x3x3 table: %zu of %d reached", q.size(), n); return d; }
struct Cub { u8 cp[8], co[8], ep[12], eo[12]; };    // by place: home corner, twist, home edge, flip
static Cub moved(const Cub& c, int m) { Cub r; for (int i = 0; i < 8; i++) r.cp[cm[m][i]] = c.cp[i], r.co[cm[m][i]] = (c.co[i] + ctw[m][i]) % 3; for (int i = 0; i < 12; i++) r.ep[em[m][i]] = c.ep[i], r.eo[em[m][i]] = c.eo[i] ^ efl[m][i]; return r; }
static int twOf(const Cub& c) { int r = 0; for (int i = 0; i < 7; i++) r = 3 * r + c.co[i]; return r; }
static int flOf(const Cub& c) { int r = 0; for (int i = 0; i < 11; i++) r = 2 * r + c.eo[i]; return r; }
static int slOf(const Cub& c) { int m = 0; for (int i = 0; i < 12; i++) if (edIx[c.ep[i]] < 4) m |= 1 << i; return slIx[m]; }   // slice edges have edIx 0..3
static int cpOf(const Cub& c) { return rankP(c.cp, 8); }
static int epOf(const Cub& c) { u8 p[8]; for (int i = 0; i < 8; i++) p[i] = edIx[c.ep[noEdge[i]]] - 4; return rankP(p, 8); }
static int spOf(const Cub& c) { u8 p[4]; for (int i = 0; i < 4; i++) p[i] = edIx[c.ep[slEdge[i]]]; return rankP(p, 4); }
static Cub home() { Cub c; for (int i = 0; i < 8; i++) c.cp[i] = i, c.co[i] = 0; for (int i = 0; i < 12; i++) c.ep[i] = i, c.eo[i] = 0; return c; }
static void buildCube3() {
  int n = 0, k = 0;
  for (int u = 0; u < 36; u++) if (isOuter(MV[u].lay)) { g10[n] = -1; if (MV[u].ax == 0 || MV[u].t == 2) g10[n] = k, U10[k++] = n; U18[n++] = u; }
  REQ(n == 18 && k == 10, "3x3x3 moves");
  for (int m = 0; m < 18; m++) {
    const Mv& u = MV[U18[m]];
    for (int i = 0; i < 8; i++) cm[m][i] = u.k[i], ctw[m][i] = axisIndex(u.k[i], STK[u.st[cornStk[i][0]]].d / 2);
    for (int i = 0; i < 12; i++) { REQ(u.w[i] % 12 == u.w[i + 12] % 12, "an outer turn parts an edge"); em[m][i] = u.w[i] % 12, efl[m][i] = u.w[i] >= 12; }
  }
  for (int i = 0; i < 12; i++) if (!isOuter(wingCubie[i].v[0])) edIx[i] = slEdge.size(), slEdge.push_back(i);
  for (int i = 0; i < 12; i++) if (isOuter(wingCubie[i].v[0])) edIx[i] = 4 + noEdge.size(), noEdge.push_back(i);
  REQ(slEdge.size() == 4 && noEdge.size() == 8, "slice");
  for (int v = 0; v < 4096; v++) { slIx[v] = -1; if (__builtin_popcount(v) == 4) slIx[v] = slMask.size(), slMask.push_back(v); }
  mTw.resize(2187 * 18), mFl.resize(2048 * 18), mSl.resize(495 * 18), mCp.resize(40320 * 10), mEp.resize(40320 * 10), mSp.resize(24 * 10);
  for (int t = 0; t < 2187; t++) { Cub c = home(); int s = 0, x = t; for (int i = 6; i >= 0; i--) s += c.co[i] = x % 3, x /= 3; c.co[7] = (21 - s) % 3; for (int m = 0; m < 18; m++) mTw[18 * t + m] = twOf(moved(c, m)); }
  for (int t = 0; t < 2048; t++) { Cub c = home(); for (int i = 0; i < 11; i++) c.eo[i] = t >> (10 - i) & 1; c.eo[11] = __builtin_popcount(t) & 1; for (int m = 0; m < 18; m++) mFl[18 * t + m] = flOf(moved(c, m)); }
  for (int t = 0; t < 495; t++) { Cub c; int a = 0, b = 0; for (int i = 0; i < 12; i++) c.ep[i] = slMask[t] >> i & 1 ? slEdge[a++] : noEdge[b++], c.eo[i] = 0; for (int i = 0; i < 8; i++) c.cp[i] = i, c.co[i] = 0; for (int m = 0; m < 18; m++) mSl[18 * t + m] = slOf(moved(c, m)); }
  for (int t = 0; t < 40320; t++) {
    u8 p[8];
    unrankP(t, p, 8);
    Cub c = home(), e = home();
    for (int i = 0; i < 8; i++) c.cp[i] = p[i], e.ep[noEdge[i]] = noEdge[p[i]];
    REQ(cpOf(c) == t && epOf(e) == t, "3x3x3 ranks");
    for (int j = 0; j < 10; j++) mCp[10 * t + j] = cpOf(moved(c, U10[j])), mEp[10 * t + j] = epOf(moved(e, U10[j]));
  }
  for (int t = 0; t < 24; t++) { u8 p[4]; unrankP(t, p, 4); Cub c = home(); for (int i = 0; i < 4; i++) c.ep[slEdge[i]] = slEdge[p[i]]; for (int j = 0; j < 10; j++) mSp[10 * t + j] = spOf(moved(c, U10[j])); }
  const int s0 = slOf(home());
  pTS = bfs(2187 * 495, s0, 18, [&](int q, int m) { return mTw[18 * (q / 495) + m] * 495 + mSl[18 * (q % 495) + m]; });
  pFS = bfs(2048 * 495, s0, 18, [&](int q, int m) { return mFl[18 * (q / 495) + m] * 495 + mSl[18 * (q % 495) + m]; });
  pTF = bfs(2187 * 2048, 0, 18, [&](int q, int m) { return mTw[18 * (q / 2048) + m] * 2048 + mFl[18 * (q % 2048) + m]; });
  pCS = bfs(40320 * 24, 0, 10, [&](int q, int m) { return mCp[10 * (q / 24) + m] * 24 + mSp[10 * (q % 24) + m]; });
  pES = bfs(40320 * 24, 0, 10, [&](int q, int m) { return mEp[10 * (q / 24) + m] * 24 + mSp[10 * (q % 24) + m]; });
}
struct Two {
  int maxLen;
  Cub start;
  vector<int> path;
  u64 tries = 0;
  bool skip(int m, int last) const { if (last < 0) return false; const Mv &a = MV[U18[last]], &b = MV[U18[m]]; return a.ax == b.ax && b.lay <= a.lay; }
  bool two(int cp, int ep, int sp, int left, int last) {
    if (!left) return true;
    for (int j = 0; j < 10; j++) {
      const int m = U10[j];
      if (skip(m, last)) continue;
      const int c = mCp[10 * cp + j], e = mEp[10 * ep + j], s = mSp[10 * sp + j];
      if (pCS[c * 24 + s] >= left || pES[e * 24 + s] >= left) continue;
      path.push_back(m);
      if (two(c, e, s, left - 1, m)) return true;
      path.pop_back();
    }
    return false;
  }
  bool one(int tw, int fl, int sl, int left, int last) {
    if (!left) {
      if (!path.empty() && g10[path.back()] >= 0) return false;    // the last move of phase 1 belongs to phase 2
      tries++;
      Cub c = start;
      for (int m : path) c = moved(c, m);
      const int cp = cpOf(c), ep = epOf(c), sp = spOf(c), h = std::max(pCS[cp * 24 + sp], pES[ep * 24 + sp]);
      for (int l = h; l + (int)path.size() <= maxLen && l <= 11; l++) if (two(cp, ep, sp, l, path.empty() ? -1 : path.back())) return true;
      return false;
    }
    for (int m = 0; m < 18; m++) {
      if (skip(m, last)) continue;
      const int t = mTw[18 * tw + m], f = mFl[18 * fl + m], s = mSl[18 * sl + m];
      if (pTS[t * 495 + s] >= left || pFS[f * 495 + s] >= left || pTF[t * 2048 + f] >= left) continue;
      path.push_back(m);
      if (one(t, f, s, left - 1, m)) return true;
      path.pop_back();
    }
    return false;
  }
};
static Cub cubOf(const Pos& P) {
  Cub c;
  for (int h = 0; h < 8; h++) { const int p = cornAt(P, h); c.cp[p] = h, c.co[p] = axisIndex(p, STK[P.s[cornStk[h][0]]].d / 2); }
  for (int e = 0; e < 12; e++) { const int a = wingAt(P, e), b = wingAt(P, e + 12); REQ(a % 12 == b % 12, "an edge is not together"); c.ep[a % 12] = e, c.eo[a % 12] = a >= 12; }
  int t = 0, f = 0;
  for (int v : c.co) t += v;
  for (int v : c.eo) f += v;
  REQ(t % 3 == 0 && f % 2 == 0 && permParity(c.cp, 8) == permParity(c.ep, 12), "not a solvable 3x3x3 position (twist %d, flips %d)", t % 3, f % 2);
  return c;
}
// P: centres solved in place.  A word of outer unit moves, at most maxLen, that solves P.  Three main axes, and the inverse position, are tried in turn.
static vector<int> solve(const Pos& P, int maxLen) {
  int rot = -1;
  for (int g = 0; g < 48; g++) if (SG[g].det == 1 && linD(SG[g].L, 0) == 2 && linD(SG[g].L, 2) == 4) rot = g;   // x -> y -> z -> x
  REQ(rot >= 0, "rotation of the axes");
  const int gs[3] = {rot, SG[rot].det == 1 ? symInv[rot] : -1, -1};
  vector<Two> v(6);
  int tag[6];
  for (int i = 0; i < 6; i++) {
    const Pos A = i & 1 ? inverted(P) : P;
    tag[i] = gs[i / 2];
    v[i].start = cubOf(tag[i] < 0 ? A : conjugated(A, tag[i])), v[i].maxLen = maxLen;
  }
  for (int d = 0; d <= maxLen; d++) for (int i = 0; i < 6; i++) {
    Two& t = v[i];
    const int a = twOf(t.start), b = flOf(t.start), c = slOf(t.start);
    if (std::max({pTS[a * 495 + c], pFS[b * 495 + c], pTF[a * 2048 + b]}) > d) continue;
    t.path.clear();
    if (!t.one(a, b, c, d, -1)) continue;
    vector<int> w;
    for (int m : t.path) w.push_back(tag[i] < 0 ? U18[m] : CONJ[symInv[tag[i]]][U18[m]]);
    if (i & 1) { std::reverse(w.begin(), w.end()); for (int& u : w) u = moveInv[u]; }
    return w;
  }
  fail("3x3x3: no word of at most %d moves found", maxLen);
}
}  // namespace c3
