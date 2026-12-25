// route.cpp -- the reviewer's own solver for stages 1 + 2, used by replay.py.  It only proposes moves; replay.py checks every solution on
// its own sticker model.
//
//   route < positions > solutions
// Input line:   id kind c0..c23 m0..m23 p
//    kind   auto | paperA paperB paperC | switchA switchB switchC | certA certB certC     (A, B, C = which pair plays the special pair)
//    c      colour (0 L, 1 R, 2 D, 3 U, 4 B, 5 F) on every centre spot;  m = place of the other wing of the same edge;  p = wing parity
// Output line:  id kind d T1 n1 n2 : tokens     tokens:  m ax lo hi t  (block turn)   |  r p0 p1 p2 s0 s1 s2  (rotation of the whole cube)
//    "#" separates stage 1 from stage 2.
// Special pair B or C: the colours are renamed by the rotation x -> y -> z -> x (once or twice), then everything is as for A.
//   paper   stage 1' (table) to a target, then the best of the 2,048 legal labellings with at most 7 more unit moves
//   cert    12-move stage 1' words until some labelling needs at most 6 more
//   switch  stage 1 (T1) and a stage 2 with the pair kept on the z axis: turns of F, B, Fw, Bw, U, D, L, R and Uw2 Dw2 Lw2 Rw2 (28 of the 43
//           moves, those of cost 1)
// auto = the author's rule: d(A) <= 11 paper; else T1(A) <= 7 switch; else pair B, then C, by its actual split; else cert.
#include "fam.h"
#include "match.h"
#include "s1p.h"
typedef std::vector<std::pair<int, int>> Matching;
struct Pos { int cen[24], mate[24], p; };
static Rows* R;
static const u64* TAB;
static std::vector<std::vector<u8>> D;
static SubsetIndex<12>* RK;
static Family BALL;
static std::string tokM(int mv) { char s[32]; const Block& b = MV[mv].b; snprintf(s, sizeof s, " m %d %d %d %d", b.ax, b.lo, b.hi, b.t); return s; }
static std::string tokR(int g) { char s[48]; const Sym& y = SYMS[g]; snprintf(s, sizeof s, " r %d %d %d %d %d %d", y.perm[0], y.perm[1], y.perm[2], y.sg[0], y.sg[1], y.sg[2]); return s; }
struct Special { u32 a, a1, b; int d, t1; };
static Special special(const Pos& x, int shift) {
  Special s{0, 0, 0, 0, 0};
  for (int i = 0; i < 24; i++) {
    int ax = (x.cen[i] / 2 + shift) % 3;
    if (ax == 2) { s.a |= 1u << i; if (x.cen[i] % 2 == 0) s.a1 |= 1u << i; }
    if (ax == 1) s.b |= 1u << i;
  }
  s.d = R->walk(TAB, s.a, s.a1, s.b, x.p, nullptr, 0);
  u32 row, c;
  R->slotOf(s.a, s.a1, s.b, row, c);
  s.t1 = R->T1[row];
  return s;
}
static Matching matching(const Pos& x) { Matching M; for (int i = 0; i < 24; i++) { REQUIRE(x.mate[x.mate[i]] == i && x.mate[i] != i, "matching"); if (i < x.mate[i]) M.push_back({i, x.mate[i]}); } return M; }
static std::vector<u32> legalSets(const Matching& M, int p) {
  std::vector<u32> v;
  for (u32 k = 0; k < 4096; k++) { u32 S = 0; for (int i = 0; i < 12; i++) S |= 1u << (k >> i & 1 ? M[i].second : M[i].first); if (labelParity(M, S) == p) v.push_back(S); }
  REQUIRE(v.size() == 2048, "2,048 legal labellings");
  return v;
}
// shortest way from (centres, w, parity) to the entry set, at most 7 unit moves, by words of up to 4 and the ball of radius 3
static bool finish(const Centre& c0, u32 w0, int p0, std::vector<int>& out) {
  int best = 99, bl = 0;
  std::vector<int> st, bw;
  std::function<void(const Centre&, u32, int, int, int)> rec = [&](const Centre& c, u32 w, int p, int left, int len) {
    int d = BALL.depthOf(centreKey(c.a, c.a1, c.b, p), w);
    if (d < 99 && len + d < best) best = len + d, bw = st, bl = len;
    if (!left) return;
    for (int u = 0; u < 36; u++) { st.push_back(u); rec({UX[u](c.a), UX[u](c.a1), UX[u](c.b)}, UW[u](w), p ^ UODD[u], left - 1, len + 1); st.pop_back(); }
  };
  for (int k = 0; k <= 4 && best == 99; k++) rec(c0, w0, p0, k, 0);
  if (best == 99) return false;
  (void)bl;
  out = bw;
  Centre c = c0;
  u32 w = w0;
  int p = p0;
  for (int u : bw) c = {UX[u](c.a), UX[u](c.a1), UX[u](c.b)}, w = UW[u](w), p ^= UODD[u];
  for (int d = BALL.depthOf(centreKey(c.a, c.a1, c.b, p), w); d > 0; d--) {
    bool ok = false;
    for (int u = 0; u < 36 && !ok; u++) {
      Centre e{UX[u](c.a), UX[u](c.a1), UX[u](c.b)};
      if (BALL.depthOf(centreKey(e.a, e.a1, e.b, p ^ UODD[u]), UW[u](w)) == d - 1) c = e, w = UW[u](w), p ^= UODD[u], out.push_back(u), ok = true;
    }
    REQUIRE(ok, "descent in the ball");
  }
  return true;
}
static int toStart(u32 a, u32 b) { for (int q : ROTS) if (SXI[q](a) == AX[2] && SXI[q](b) == AX[1]) return q; fail("no rotation to the stage 3 frame"); }
// stage 1' + stage 2'.  goal2 = 7 (paper) or 6 (cert); tries = number of stage 1' words that may be tried
static bool paper(const Pos& x, const Special& s, int goal2, int tries, u64 seed, std::string& tok, int& n1, int& n2) {
  Matching M = matching(x);
  std::vector<u32> L = legalSets(M, x.p);
  for (int t = 0; t < tries; t++) {
    std::vector<int> w1;
    n1 = R->walk(TAB, s.a, s.a1, s.b, x.p, &w1, seed * 1000 + t + 1);
    Centre c{s.a, s.a1, s.b};
    Perm W;
    for (int i = 0; i < 24; i++) W[i] = i;
    int p = x.p;
    for (int u : w1) { c = {UX[u](c.a), UX[u](c.a1), UX[u](c.b)}; p ^= UODD[u]; for (int i = 0; i < 24; i++) W[i] = MV[UNIT[u]].a.w[W[i]]; }
    REQUIRE(Rows::isTarget(c.a, c.a1, c.b, p), "stage 1' word");
    int q = -1;
    for (int g : ROTS) if (SXI[g](c.a) == AX[2]) { q = g; break; }
    int col = columnOf(AX[2], SXI[q](c.a1), SXI[q](c.b), 0);
    REQUIRE(col >= 0, "column");
    Img im(W);
    int best = 99;
    u32 bs = 0;
    for (u32 S : L) { int d = D[col][(*RK)(SWI[q](im(S)))]; if (d < best) best = d, bs = S; }
    if (goal2 == 7) REQUIRE(best <= 7, "B_7 IS NOT EMPTY: a stage 1' target without a labelling within 7");
    if (best > goal2) continue;
    std::vector<int> w2;
    REQUIRE(finish(c, im(bs), 0, w2), "stage 2' word not found");
    REQUIRE((int)w2.size() == best, "stage 2' word has length %zu, the family table says %d", w2.size(), best);
    n2 = best;
    for (int u : w1) tok += tokM(UNIT[u]);
    tok += " #";
    for (int u : w2) tok += tokM(UNIT[u]), c = {UX[u](c.a), UX[u](c.a1), UX[u](c.b)};
    tok += tokR(toStart(c.a, c.b));
    return true;
  }
  return false;
}
//--------------------------------------------------------------- the 43-move stage 2 (its 28 moves of cost 1), special pair fixed on the z axis
struct Stage2 {
  std::vector<int> mv;               // indices in MV
  std::vector<u64> hash;             // key | depth << 60, ~0 = empty
  u64 mask = 0;
  static const int RADIUS = 5;
  std::vector<u32> pat;              // the 70 ways to split the z axis spots; on the way all 70 occur, start and goal have one of the 12 in P12
  u64 key(u32 w, u32 b, u32 a1, int p) const {
    size_t k = std::find(pat.begin(), pat.end(), a1) - pat.begin();
    REQUIRE(k < 70, "special pair left its axis");
    return (u64)w | (u64)b << 24 | (u64)k << 48 | (u64)p << 55;
  }
  static u64 mix(u64 k) { k ^= k >> 31; k *= 0x9E3779B97F4A7C15ull; k ^= k >> 29; return k; }
  int depth(u64 k) const { for (u64 h = mix(k) & mask;; h = (h + 1) & mask) { if (hash[h] == ~0ull) return 99; if ((hash[h] & ((1ull << 60) - 1)) == k) return hash[h] >> 60; } }
  bool put(u64 k, int d) { for (u64 h = mix(k) & mask;; h = (h + 1) & mask) { if (hash[h] == ~0ull) { hash[h] = k | (u64)d << 60; return true; } if ((hash[h] & ((1ull << 60) - 1)) == k) return false; } }
  std::vector<Img> cx, wx;
  std::vector<std::array<u8, 70>> px;
  void init() {
    for (u32 m = 0; m < 256; m++) if (__builtin_popcount(m) == 4) pat.push_back(scatter(m, AX[2]));
    for (int m = 0; m < 81; m++) {
      const Block& b = MV[m].b;
      bool outer = b.lo == b.hi && (b.lo == 0 || b.lo == 3), wide = (b.lo == 0 && b.hi == 1) || (b.lo == 2 && b.hi == 3);
      if (outer || (wide && (b.ax == 2 || b.t == 2))) mv.push_back(m);
    }
    REQUIRE(mv.size() == 28, "28 moves of cost 1");
    for (int m : mv) {
      cx.emplace_back(MV[m].a.c), wx.emplace_back(MV[m].a.w);
      std::array<u8, 70> t;
      for (int k = 0; k < 70; k++) { auto it = std::find(pat.begin(), pat.end(), cx.back()(pat[k])); REQUIRE(it != pat.end(), "a stage 2 move takes the special pair off its axis"); t[k] = it - pat.begin(); }
      px.push_back(t);
    }
    hash.assign(1ull << 24, ~0ull);
    mask = hash.size() - 1;
    std::vector<u64> cur, nx;
    for (int h = 0; h < 2; h++) for (int y = 0; y < 2; y++) for (u32 a1 : P12[2]) { u64 k = key(h ? FULL24 ^ LOWW : LOWW, AX[y], a1, 0); if (put(k, 0)) cur.push_back(k); }
    size_t tot = cur.size();
    for (int d = 1; d <= RADIUS; d++) {
      nx.clear();
      for (u64 k : cur) for (size_t j = 0; j < mv.size(); j++) { u64 q = move(k, j); if (put(q, d)) { if (d < RADIUS) nx.push_back(q); tot++; } }
      REQUIRE(tot < hash.size() * 3 / 4, "stage 2 ball too large");
      cur.swap(nx);
    }
    fprintf(stderr, "stage 2 ball: %zu states within %d moves  (%.0f s, %.2f GB)\n", tot, RADIUS, secs(), memNow() / 1e9);
  }
  inline u64 move(u64 k, int j) const { return (u64)wx[j](k & FULL24) | (u64)cx[j](k >> 24 & FULL24) << 24 | (u64)px[j][k >> 48 & 127] << 48 | ((k >> 55 & 1) ^ MV[mv[j]].a.wodd) << 55; }
  bool solve(const std::vector<u32>& L, u32 b, u32 a1, int p, int maxLen, std::vector<int>& out) const {
    std::vector<int> st;
    bool ok = false;
    std::vector<u64> cur0;
    for (u32 S : L) if (S & 1) cur0.push_back(key(S, b, a1, p));  // a labelling and its complement are equally far
    REQUIRE(cur0.size() == 1024, "half of the labellings");
    std::function<void(const std::vector<u64>&, int)> rec = [&](const std::vector<u64>& v, int left) {
      if (ok) return;
      if (!left) {
        for (u64 k : v) {
          int d = depth(k);
          if (d > RADIUS || (int)st.size() + d > maxLen) continue;
          out = st;
          for (u64 q = k; d > 0; d--) { bool f = false; for (size_t j = 0; j < mv.size() && !f; j++) if (depth(move(q, j)) == d - 1) q = move(q, j), out.push_back(j), f = true; REQUIRE(f, "stage 2 descent"); }
          ok = true;
          return;
        }
        return;
      }
      std::vector<u64> n(v.size());
      for (size_t j = 0; j < mv.size() && !ok; j++) {
        if (!st.empty()) { const Block &x = MV[mv[j]].b, &y = MV[mv[st.back()]].b; if (x.ax == y.ax && (x.lo < y.lo || (x.lo == y.lo && x.hi <= y.hi))) continue; }
        for (size_t i = 0; i < v.size(); i++) n[i] = move(v[i], j);
        st.push_back(j);
        rec(n, left - 1);
        st.pop_back();
      }
    };
    for (int k = 0; k <= 7 && !ok; k++) rec(cur0, k);
    return ok;
  }
};
static Stage2* S2 = nullptr;
static bool byStage1(const Pos& x, const Special& s, std::string& tok, int& n1, int& n2) {
  if (!S2) S2 = new Stage2(), S2->init();
  u32 a = s.a, a1 = s.a1, b = s.b;
  int p = x.p;
  Perm W;
  for (int i = 0; i < 24; i++) W[i] = i;
  auto t1 = [&](u32 A, u32 A1) { u32 row, c; R->slotOf(A, A1, scatter(0xff, FULL24 ^ A), row, c); return (int)R->T1[row]; };
  n1 = s.t1;
  for (int t = n1; t > 0; t--) {
    bool ok = false;
    for (int u = 0; u < 36 && !ok; u++) if (t1(UX[u](a), UX[u](a1)) == t - 1) {
      a = UX[u](a), a1 = UX[u](a1), b = UX[u](b), p ^= UODD[u], ok = true;
      for (int i = 0; i < 24; i++) W[i] = MV[UNIT[u]].a.w[W[i]];
      tok += tokM(UNIT[u]);
    }
    REQUIRE(ok, "stage 1 descent");
  }
  int ax = axisOfSet(a);
  REQUIRE(ax >= 0 && inP12(ax, a1), "stage 1 end");
  int q = -1;
  for (int g : ROTS) if (SXI[g](a) == AX[2]) { q = g; break; }
  tok += " #" + tokR(q);
  a1 = SXI[q](a1), b = SXI[q](b);
  for (int i = 0; i < 24; i++) W[i] = SYMS[q].a.w[W[i]];
  Img im(W);
  std::vector<u32> L;
  for (u32 S : legalSets(matching(x), x.p)) L.push_back(im(S));
  std::vector<int> w2;
  if (!S2->solve(L, b, a1, p, 11, w2)) return false;
  n2 = w2.size();
  for (int j : w2) tok += tokM(S2->mv[j]), b = S2->cx[j](b);
  tok += tokR(toStart(AX[2], b));
  return true;
}
int main() {
  memCap(1.9);
  geomInit();
  R = new Rows();
  R->load();
  TableFile T(R->n);
  TAB = T.t;
  RK = new SubsetIndex<12>();
  {
    FILE* f = fopen((dataDir() + "/famD.bin").c_str(), "rb");
    REQUIRE(f, "famD.bin");
    D.assign(NCOL, std::vector<u8>(RK->set.size()));
    for (auto& d : D) REQUIRE(fread(d.data(), 1, d.size(), f) == d.size(), "famD.bin");
    fclose(f);
  }
  BALL.build(3);
  char kind[32];
  long id;
  while (scanf("%ld %31s", &id, kind) == 2) {
    Pos x;
    for (int& c : x.cen) REQUIRE(scanf("%d", &c) == 1, "input");
    for (int& m : x.mate) REQUIRE(scanf("%d", &m) == 1, "input");
    REQUIRE(scanf("%d", &x.p) == 1, "input");
    std::string k = kind, tok;
    Special s[3];
    for (int i = 0; i < 3; i++) s[i] = special(x, i);
    if (k == "auto") {
      k = "certA";
      if (s[0].d <= 11) k = "paperA";
      else if (s[0].t1 <= 7) k = "switchA";
      else for (int i = 1; i < 3 && k == "certA"; i++) { if (s[i].t1 <= 7) k = std::string("switch") + "ABC"[i]; else if (s[i].d <= 11) k = std::string("paper") + "ABC"[i]; }
    }
    int i = k.back() - 'A', n1 = 0, n2 = 0;
    REQUIRE(i >= 0 && i < 3, "kind");
    bool ok;
    if (k.compare(0, 5, "paper") == 0) ok = paper(x, s[i], 7, 1, id + 7, tok, n1, n2);
    else if (k.compare(0, 4, "cert") == 0) ok = paper(x, s[i], 6, 3000, id + 7, tok, n1, n2);
    else ok = byStage1(x, s[i], tok, n1, n2);
    REQUIRE(ok, "position %ld, route %s: no solution within the claimed length", id, k.c_str());
    printf("%ld %s %d %d %d %d :%s\n", id, k.c_str(), s[i].d, s[i].t1, n1, n2, tok.c_str());
    fflush(stdout);
  }
  fprintf(stderr, "route: %.0f s, peak %.2f GB\n", secs(), memPeak / 1e9);
}
