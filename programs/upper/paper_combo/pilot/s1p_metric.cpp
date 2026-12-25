// s1p_metric.cpp -- EXACT distance tables of the parity-aware stage 1' ("coarse centres") for any metric and several goals.  It generalises
// ../stage1p_table.cpp (OBTM only).  Uses only the headers ../m12_*.h and ../../up4.h.
// The paper uses three tables: BTM zg (Computation 6.2), SSTM p12 and SSTM zg (Computation 8.4).
//
// STATE (a, a1, b, par) of ../m12_common.h's coordinate: a = pair-A centre spots (8 of 24), a1 = colour-B spots (4 of a), b = pair-B spots (8 of
// the other 16), par = wing permutation sign.  Raw states 735,471 x 70 x 12,870 x 2 = 1,325,171,647,800.
// GOALS (all closed under the 192 maps below; unittest checks it):
//   p12   a on an axis with a1 in that axis's 12-pattern orbit (stage 1's P12), b on another axis, par = 0.          72 raw states
//         (the stage-1' target of ../stage1p_table.cpp and of Byun's preprint)
//   c0    the same with a1 one of the two FACES of a's axis (column class 0 of ../families.cpp: pair A's faces solved).  12 raw states
//   zeta  a on an axis, EXCEPT a1 in the 16-pattern orbit of 390000 (closed under the axis symmetries and complement) with b on another
//         axis and par = 1: the one column class where the 43-move SSTM stage 2 from all 70 patterns needs 12.
//                                                                                                               5,405,304 raw states
//   zetac a coarser rule: the zeta goal with the bad patterns excluded for both parities.   5,405,208 raw states
//   zg    a on an axis with a GOOD stage-2 start column (a1, b, par): S1P_GOOD = colgood.cpp's table (see GOAL 4 below)
// UNIT MOVES.  The distance is the plain BFS distance over the metric's unit moves:
//   SSTM  the 36 single-layer moves; every cost-2 block ([0,1], [1,2], [2,3]) is exactly the product of its two layers (no rotation).
//   OBTM  the 36 cost-1 moves; every cost-2 move is rotation o unit o unit and rotations move to the end (as in stage1p_table.cpp).
//   BTM   all 63 moves (every move costs 1).
// unittest checks these facts on the move tables; rawcheck (plain BFS, all 63 moves with metric costs, no symmetry) and verify (IDA* with
// all 63 moves and metric costs) compare with the table.
//
// SYMMETRY AND INDEX exactly as stage1p_table.cpp: classes under 192 maps (48 cube symmetries x renaming pair A's colours x exchanging
// pairs B and C); row = a up to the 48 symmetries (15,582 rows), a1 normalised by ac (35), b normalised by bc (6,435), par.  2 bits per
// slot: 3 = unvisited, else (distance mod 3).  Exact distance = length of the walk to a neighbour of value (v - 1) mod 3.
//
// SNAPSHOT.  S1P_SNAP=L writes le<L>.bits right after layer L is complete: 1 bit per slot (15,582 rows x 7,039 words), set iff the
// class is at distance <= L.  This is what the route scan needs ("paper route possible") and cannot be read off a mod-3 table.
// RECORD.  Layers >= S1P_REC (default 10) are written as sorted lists layer_<d>.bin unless a layer exceeds 40,000,000 classes.
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/s1p_metric" s1p_metric.cpp
//   "$TMPDIR/s1p_metric" <SSTM|OBTM|BTM> <p12|c0|zeta|zetac|zg> unittest (light)  move facts, goal invariance, index, canonical count
//   "$TMPDIR/s1p_metric" <metric> <goal> rawcheck <K>                    (light)  plain BFS vs class BFS, depth <= K
//   S1P_SNAP=L M12_MEMCAP=4000000000 M12_THREADS=6 nice -n 10 "$TMPDIR/s1p_metric" <metric> <goal> build     (heavy, 1.76 GB)
//   M12_MEMCAP=4000000000 M12_THREADS=6 nice -n 10 "$TMPDIR/s1p_metric" <metric> <goal> verify <N> [deepN] [L]
// Files go to S1P_DIR (default "$CUBE_DATA/stage1p_<metric>[_c0|_zeta|_zetac|_zg]", lower case; for OBTM "pilot_obtm_check...", so
// that the files of ../stage1p_table.cpp are never overwritten).  The small tables T1 and PM: see ../m12_tables.h.
#include "../m12_tables.h"

static int MET = -1, GOAL = -1;  // MET: 0 SSTM, 1 OBTM, 2 BTM; GOAL: 0 p12, 1 c0, 2 zeta, 3 zetac, 4 zg
// GOAL 4 "zg": a on an axis and the stage-2 start column (a1, b, par), regripped so that a's axis is F/B, is
// GOOD in the frame-free bit table of colgood.cpp (file S1P_GOOD): proved covered by the exact labelling test at the
// depth of that table (BTM ext47: depth 8; SSTM ext: depth 9).  The goal states counted by forEachGoal must equal 3 x (good entries).
static string TAG;               // e.g. "BTM_c0"
static const u32 NA = 35, NBB = 6435, PERROW = NA * NBB * 2, WPR = (PERROW + 31) / 32, BPR = (PERROW + 63) / 64;
static const u64 EXPECT_CLASSES = 6902491710ull, EXPECT_RAW = 1325171647800ull;
static const u32 BADSEED = 0x390000;
static u32 AXM[3];
static vector<u32> P12X[3], C0X[3], BADX[3];
static vector<int> UM, MV;  // the unit moves; all 63 moves sorted by axis (for IDA*)
static vector<u32> U3of7, U7of15;
static size_t NROWS;
static string DIR;
static u64 GOALRAW = 0;  // number of raw goal states (counted by forEachGoal)

static inline int axisOf(u32 m) { return m == AXM[2] ? 2 : m == AXM[1] ? 1 : m == AXM[0] ? 0 : -1; }
static inline bool inList(const vector<u32>& v, u32 q) {
  for (u32 t : v)
    if (t == q) return true;
  return false;
}
static inline bool onOtherAxis(int x, u32 b) {
  int y = axisOf(b);
  return y >= 0 && y != x;
}
static vector<u64> GOODBITS;        // zg: frame-free good-column bits of colgood.cpp
static int ROTX[3] = {-1, -1, -1};  // a proper rotation taking axis x onto the F/B axis (set in setup)
static u64 GOODN = 0;               // good entries in GOODBITS
static inline bool goodCol(int x, u32 a1, u32 b, int p) {
  const int q = ROTX[x];
  u32 v = SX[q](a1), u = SX[q](b);
  u32 idx = (pext24(u, ALL ^ FBs) << 8 | pext24(v, FBs)) << 1 | p;
  return GOODBITS[idx >> 6] >> (idx & 63) & 1;
}
static void loadGood(const string& path) {
  GOODBITS.assign((1u << 25) / 64, 0);
  FILE* f = fopen(path.c_str(), "rb");
  CHECK(f, "cannot open the good-column table %s (S1P_GOOD)", path.c_str());
  CHECK(fread(GOODBITS.data(), 8, GOODBITS.size(), f) == GOODBITS.size() && fgetc(f) == EOF, "size of %s", path.c_str());
  fclose(f);
  GOODN = 0;
  for (u32 idx = 0; idx < (1u << 25); idx++)
    if (GOODBITS[idx >> 6] >> (idx & 63) & 1) {
      CHECK(__builtin_popcount(idx >> 9) == 8 && __builtin_popcount(idx >> 1 & 255) == 4, "invalid good entry %u", idx);
      GOODN++;
    }
}
static bool isTarget(u32 a, u32 a1, u32 b, int p) {
  int x = axisOf(a);
  if (x < 0) return false;
  if (GOAL == 4) return goodCol(x, a1, b, p);
  if (GOAL == 2) return !(p == 1 && onOtherAxis(x, b) && inList(BADX[x], a1));
  if (GOAL == 3) return !(onOtherAxis(x, b) && inList(BADX[x], a1));  // coarse rule: both parities excluded
  if (p || !onOtherAxis(x, b)) return false;
  return inList(GOAL == 1 ? C0X[x] : P12X[x], a1);
}
// every raw goal state, once
template<class F> static void forEachGoal(F f) {
  for (int x = 0; x < 3; x++) {
    if (GOAL >= 2) {
      u32 A = AXM[x], cA = ALL ^ A;
      for (u32 k = 0; k < 70; k++) {
        u32 a1 = pdep24(U4of8[k], A);
        for (u32 j = 0; j < 12870; j++) {
          u32 b = pdep24(U8of16[j], cA);
          for (int p = 0; p < 2; p++)
            if (isTarget(A, a1, b, p)) f(A, a1, b, p);
        }
      }
    } else
      for (u32 q : (GOAL == 1 ? C0X[x] : P12X[x]))
        for (int y = 0; y < 3; y++)
          if (y != x) f(AXM[x], q, AXM[y], 0);
  }
}
//------------------------------------------------------------------------------------------ index (as stage1p_table.cpp)
static inline u32 keyOf(u32 A, u32 cA, u32 lA, u32 lC, u32 x1, u32 xb) {
  if (!(x1 & lA)) x1 ^= A;
  if (!(xb & lC)) xb ^= cA;
  return rankSet(pext24(x1, A) >> 1) * NBB + rankSet(pext24(xb, cA) >> 1);
}
static inline u64 canonIdx(u32 a, u32 a1, u32 b, int p, int* ties = nullptr) {
  u32 r = rankSet(a), cr = PMI.rc[r];
  int row = PMI.rowOf[cr], e = PMI.re[r];
  u32 A = U8[cr], cA = ALL ^ A, lA = A & -A, lC = cA & -cA;
  u32 x1 = SX[e](a1), xb = SX[e](b);
  const vector<u8>& S = PMI.stab[row];
  u32 best = keyOf(A, cA, lA, lC, x1, xb);
  int n = 1;
  for (size_t k = 1; k < S.size(); k++) {
    u32 q = keyOf(A, cA, lA, lC, SX[S[k]](x1), SX[S[k]](xb));
    if (q < best) best = q, n = 1;
    else if (q == best) n++;
  }
  if (ties) *ties = n;
  return (u64)row * PERROW + (u64)best * 2 + p;
}
static inline void decode(u64 gi, u32& a, u32& a1, u32& b, int& p) {
  u64 row = gi / PERROW;
  u32 s = gi % PERROW, key = s >> 1;
  p = s & 1;
  a = U8[PMI.rowRank[row]];
  a1 = pdep24(1 | U3of7[key / NBB] << 1, a);
  b = pdep24(1 | U7of15[key % NBB] << 1, ALL ^ a);
}
static inline u64 nbr(int m, u32 a, u32 a1, u32 b, int p) { return canonIdx(MX[m](a), MX[m](a1), MX[m](b), p ^ MSG[m]); }
static inline bool trivialRow(u64 row) { return PMI.stab[row].size() == 1; }
static inline bool isCanon(u64 gi) {
  if (trivialRow(gi / PERROW)) return true;
  u32 a, a1, b;
  int p;
  decode(gi, a, a1, b, p);
  return canonIdx(a, a1, b, p) == gi;
}
static inline u32 weightOf(u64 gi) {
  if (trivialRow(gi / PERROW)) return 192;
  u32 a, a1, b;
  int p, n;
  decode(gi, a, a1, b, p);
  CHECK(canonIdx(a, a1, b, p, &n) == gi, "weight of a non-canonical slot");
  return 192 / n;
}
struct RowMove {
  u32 trow;
  int nh;
  u8 dpar;
  vector<u16> t1, tb;
  void build(u32 srow, int m, const u32* X1, const u32* XB) {
    u32 A = U8[PMI.rowRank[srow]], a2 = MX[m](A), r = rankSet(a2), cr = PMI.rc[r];
    trow = PMI.rowOf[cr];
    int e = PMI.re[r];
    u32 TA = U8[cr], cT = ALL ^ TA, lA = TA & -TA, lC = cT & -cT;
    const vector<u8>& S = PMI.stab[trow];
    nh = S.size();
    dpar = MSG[m];
    t1.resize(nh * NA);
    tb.resize(nh * NBB);
    for (u32 i = 0; i < NA; i++) {
      u32 y = SX[e](MX[m](X1[i]));
      for (int k = 0; k < nh; k++) {
        u32 z = k ? SX[S[k]](y) : y;
        if (!(z & lA)) z ^= TA;
        t1[k * NA + i] = rankSet(pext24(z, TA) >> 1);
      }
    }
    for (u32 i = 0; i < NBB; i++) {
      u32 y = SX[e](MX[m](XB[i]));
      for (int k = 0; k < nh; k++) {
        u32 z = k ? SX[S[k]](y) : y;
        if (!(z & lC)) z ^= cT;
        tb[k * NBB + i] = rankSet(pext24(z, cT) >> 1);
      }
    }
  }
  inline u32 slot(u32 s) const {
    u32 key = s >> 1, i1 = key / NBB, ib = key % NBB, best = t1[i1] * NBB + tb[ib];
    for (int k = 1; k < nh; k++) best = min(best, (u32)t1[k * NA + i1] * NBB + tb[k * NBB + ib]);
    return best * 2 + ((s & 1) ^ dpar);
  }
};
static void rowMasks(u32 row, u32* X1, u32* XB) {
  u32 A = U8[PMI.rowRank[row]], cA = ALL ^ A;
  for (u32 i = 0; i < NA; i++) X1[i] = pdep24(1 | U3of7[i] << 1, A);
  for (u32 i = 0; i < NBB; i++) XB[i] = pdep24(1 | U7of15[i] << 1, cA);
}
//------------------------------------------------------------------------------------------ setup and checks
static void setup(const string& metric, const string& goal) {
  MET = metric == "SSTM" ? 0 : metric == "OBTM" ? 1 : metric == "BTM" ? 2 : -1;
  GOAL = goal == "p12" ? 0 : goal == "c0" ? 1 : goal == "zeta" ? 2 : goal == "zetac" ? 3 : goal == "zg" ? 4 : -1;
  CHECK(MET >= 0 && GOAL >= 0, "metric SSTM|OBTM|BTM, goal p12|c0|zeta|zetac|zg");
  TAG = string(metricName(MET)) + (GOAL == 1 ? "_c0" : GOAL == 2 ? "_zeta" : GOAL == 3 ? "_zetac" : GOAL == 4 ? "_zg" : "");
  initGeometry();
  initUnrank();
  AXM[0] = RLs, AXM[1] = UDs, AXM[2] = FBs;
  CHECK(FBs == 0xff0000u && Bface == 0x0f0000u && P12[0] == Bface, "geometry (FBs %06x Bface %06x P12[0] %06x)", FBs, Bface, P12[0]);
  // the 16 bad patterns on F/B: the orbit of 390000 under the 16 symmetries keeping F/B, and complements
  set<u32> bad;
  CHECK(__builtin_popcount(BADSEED) == 4 && !(BADSEED & ~FBs), "bad seed");
  for (int g = 0; g < 48; g++)
    if (SX[g](FBs) == FBs) {
      u32 t = SX[g](BADSEED);
      bad.insert(t);
      bad.insert(FBs ^ t);
    }
  CHECK(bad.size() == 16, "bad orbit has %zu patterns", bad.size());
  for (u32 p : P12) CHECK(!bad.count(p), "the bad orbit meets P12");
  for (int x = 0; x < 3; x++) {
    set<u32> s, c, z;
    for (int q = 0; q < 48; q++)
      if (SDET[q] == 1 && SX[q](FBs) == AXM[x]) {
        for (u32 p : P12) s.insert(SX[q](p));
        c.insert(SX[q](Bface));
        c.insert(SX[q](FBs ^ Bface));
        for (u32 p : bad) z.insert(SX[q](p));
      }
    P12X[x].assign(s.begin(), s.end());
    C0X[x].assign(c.begin(), c.end());
    BADX[x].assign(z.begin(), z.end());
    CHECK(P12X[x].size() == 12 && C0X[x].size() == 2 && BADX[x].size() == 16, "pattern sets on axis %d", x);
    for (u32 q : C0X[x]) CHECK(inList(P12X[x], q), "a solved-face pattern is not in P12");
    for (int q = 0; q < 48 && ROTX[x] < 0; q++)
      if (SDET[q] == 1 && SX[q](AXM[x]) == FBs) ROTX[x] = q;
    CHECK(ROTX[x] >= 0, "no rotation takes axis %d onto F/B", x);
  }
  if (GOAL == 4) {
    CHECK(getenv("S1P_GOOD"), "goal zg needs S1P_GOOD=<good-column bits of colgood.cpp>");
    loadGood(getenv("S1P_GOOD"));
    printf("zg goal: %s, %llu good entries (8-of-16 x 4-of-8 x parity)\n", getenv("S1P_GOOD"), (unsigned long long)GOODN);
  }
  for (int m = 0; m < NBM; m++) {
    int c = moveCost(BMV[m], MET);
    CHECK(c == 1 || c == 2, "move cost %d", c);
    if (c == 1) UM.push_back(m);
  }
  CHECK(UM.size() == (MET == 2 ? 63u : 36u), "unit moves %zu", UM.size());
  for (int a = 0; a < 3; a++)
    for (int m = 0; m < NBM; m++)
      if (BMV[m].ax == a) MV.push_back(m);
  U3of7 = unrankList(7, 3);
  U7of15 = unrankList(15, 7);
  CHECK(U3of7.size() == NA && U7of15.size() == NBB, "unrank lists");
  PMI.init();
  NROWS = PMI.rowRank.size();
  CHECK(NROWS == 15582, "rows %zu", NROWS);
  string low = TAG;
  for (auto& ch : low) ch = tolower(ch);
  DIR = getenv("S1P_DIR") ? string(getenv("S1P_DIR")) : cubeData(MET == 1 ? "pilot_obtm_check_" + low : "stage1p_" + low);
  GOALRAW = 0;
  forEachGoal([&](u32, u32, u32, int) { GOALRAW++; });
  u64 expect = GOAL == 0 ? 72 : GOAL == 1 ? 12 : GOAL == 4 ? 3 * GOODN : 3ull * 70 * 12870 * 2 - 3 * 16 * 2 * (GOAL == 3 ? 2 : 1);
  CHECK(GOALRAW == expect, "goal states %llu, expected %llu", (unsigned long long)GOALRAW, (unsigned long long)expect);
}
static u32 posMap(const MT& t, int i) { return __builtin_ctz(t(1u << i)); }
static St randomGoal(mt19937_64& rng) {  // a random raw goal state (zeta: random axis, pattern, b, par until it is a goal)
  for (;;) {
    int x = rng() % 3;
    u32 A = AXM[x], cA = ALL ^ A;
    St s{A, 0, 0, 0, 0};
    if (GOAL >= 2) {
      s.a1 = pdep24(U4of8[rng() % 70], A);
      s.b = (rng() % 4 == 0) ? AXM[(x + 1 + rng() % 2) % 3] : pdep24(U8of16[rng() % 12870], cA);
      s.par = rng() & 1;
      if (rng() % 4 == 0) s.a1 = BADX[x][rng() % 16];
    } else {
      const auto& L = GOAL == 1 ? C0X[x] : P12X[x];
      s.a1 = L[rng() % L.size()];
      s.b = AXM[(x + 1 + rng() % 2) % 3];
    }
    s.w = (u32)(rng() & 0xffffff);
    if (isTarget(s.a, s.a1, s.b, s.par)) return s;
  }
}
static void unitTest() {
  mt19937_64 rng(7);
  vector<St> R;
  for (int i = 0; i < 16; i++) R.push_back(randomState(rng));
  auto same = [&](const St& x, const St& y) { return x.a == y.a && x.a1 == y.a1 && x.b == y.b && x.w == y.w && x.par == y.par; };
  vector<int> rot;
  for (int q = 0; q < 48; q++)
    if (SDET[q] == 1) rot.push_back(q);
  CHECK(rot.size() == 24, "rotations");
  for (int q : rot) CHECK(permSign(SYM[q].w, 24) == 0, "a rotation is an odd wing permutation");
  auto rotSt = [&](int q, const St& s) { return St{SX[q](s.a), SX[q](s.a1), SX[q](s.b), SW[q](s.w), s.par}; };
  // (1) every cost-2 move = unit o unit (SSTM: exactly; OBTM: up to a rotation at the end; BTM has none)
  int c2 = 0;
  for (int m = 0; m < NBM; m++) {
    if (moveCost(BMV[m], MET) != 2) continue;
    c2++;
    bool found = false;
    int qmax = MET == 1 ? 24 : 0;
    for (int u1 : UM)
      for (int u2 : UM)
        for (int qi = -1; qi < qmax && !found; qi++) {
          bool ok = true;
          for (auto& s : R) {
            St t = applyMove(u2, applyMove(u1, s));
            if (qi >= 0) t = rotSt(rot[qi], t);
            if (!same(t, applyMove(m, s))) { ok = false; break; }
          }
          found |= ok;
        }
    CHECK(found, "cost-2 move %d is not %s", m, MET == 1 ? "rotation o unit o unit" : "unit o unit");
  }
  CHECK(c2 == (MET == 2 ? 0 : 27), "cost-2 moves %d", c2);
  // (2) unit moves are closed under conjugation by rotations (needed for OBTM; true for all three)
  for (int q : rot)
    for (int u : UM) {
      bool found = false;
      for (int v : UM) {
        bool ok = MSG[u] == MSG[v];
        for (int i = 0; i < 24 && ok; i++) {
          ok &= posMap(SX[q], posMap(MX[u], i)) == posMap(MX[v], posMap(SX[q], i));
          ok &= posMap(SW[q], posMap(MW[u], i)) == posMap(MW[v], posMap(SW[q], i));
        }
        found |= ok;
      }
      CHECK(found, "rotation %d does not conjugate unit move %d to a unit move", q, u);
    }
  // (3) the 192 maps keep the goal (both ways, on goal states and on random states) and map unit moves to unit moves (w ignored)
  vector<St> G;
  if (GOAL >= 2)
    for (int i = 0; i < 4000; i++) G.push_back(randomGoal(rng));
  else
    forEachGoal([&](u32 a, u32 a1, u32 b, int p) { G.push_back(St{a, a1, b, 0, (u8)p}); });
  vector<St> NG;  // random states, and goal-like states that are NOT goals (zeta: the excluded bad states)
  for (int i = 0; i < 4000; i++) NG.push_back(randomState(rng));
  if (GOAL == 4)  // zg: many states on an axis, goal or not (random pattern, b and parity), so that membership is tested both ways
    for (int i = 0; i < 8000; i++) {
      int x = rng() % 3;
      u32 A = AXM[x];
      NG.push_back(St{A, pdep24(U4of8[rng() % 70], A), pdep24(U8of16[rng() % 12870], ALL ^ A), (u32)(rng() & 0xffffff), (u8)(rng() & 1)});
    }
  for (int x = 0; x < 3; x++)
    for (u32 q : BADX[x])
      for (int y = 0; y < 3; y++)
        if (y != x) NG.push_back(St{AXM[x], q, AXM[y], 0, 1});
  int ng = 0;
  for (int g = 0; g < 48; g++)
    for (int f = 0; f < 4; f++) {
      Sym y{g, (bool)(f & 1), (bool)(f & 2), false};
      for (auto& t : G) {
        St u = applySym(y, t);
        CHECK(isTarget(u.a, u.a1, u.b, u.par), "map (%d,%d) moves a goal state out", g, f);
      }
      for (auto& t : NG) {
        St u = applySym(y, t);
        CHECK(isTarget(u.a, u.a1, u.b, u.par) == isTarget(t.a, t.a1, t.b, t.par), "map (%d,%d) changes goal membership", g, f);
      }
      for (int m : UM) {
        bool found = false;
        for (int m2 : UM) {
          bool ok = true;
          for (auto& s : R) {
            St x = applySym(y, applyMove(m, s)), z = applyMove(m2, applySym(y, s));
            if (x.a != z.a || x.a1 != z.a1 || x.b != z.b || x.par != z.par) { ok = false; break; }
          }
          found |= ok;
        }
        CHECK(found, "map (%d,%d) does not take unit move %d to a unit move", g, f, m);
      }
      ng++;
    }
  if (MET == 1) CHECK(GOAL < 2, "the OBTM unit-move reduction needs a rotation-invariant goal: use p12 or c0");
  printf("move facts (%s): %d cost-2 moves = %s; %zu unit moves closed under the 24 rotations; %d maps keep the %s goal (%zu goal states, "
         "%zu others) and the unit moves\n", metricName(MET), c2, MET == 1 ? "rotation o unit o unit" : MET == 0 ? "unit o unit (no rotation)" : "none",
         UM.size(), ng, TAG.c_str(), G.size(), NG.size());
  // rotations keep the goal (OBTM moves rotations to the end of a word)
  for (int q : rot)
    for (auto& t : G) CHECK(isTarget(SX[q](t.a), SX[q](t.a1), SX[q](t.b), t.par), "rotation %d moves a goal state out", q);
  // (4) index round trip
  for (int it = 0; it < 20000; it++) {
    St s = it % 4 ? randomState(rng) : randomGoal(rng);
    int n;
    u64 gi = canonIdx(s.a, s.a1, s.b, s.par, &n);
    u32 a, a1, b;
    int p, n2;
    decode(gi, a, a1, b, p);
    CHECK(canonIdx(a, a1, b, p, &n2) == gi && n2 == n, "round trip");
    bool inOrbit = false;
    for (int g = 0; g < 48 && !inOrbit; g++)
      for (int f = 0; f < 4 && !inOrbit; f++) {
        St u = applySym(Sym{g, (bool)(f & 1), (bool)(f & 2), false}, s);
        inOrbit = u.a == a && u.a1 == a1 && u.b == b && u.par == p;
      }
    CHECK(inOrbit, "decoded state not in the orbit");
    CHECK(isTarget(s.a, s.a1, s.b, s.par) == isTarget(a, a1, b, p), "goal not a class property");
  }
  // (5) batched neighbour tables = direct canonical neighbours
  vector<u32> X1(NA), XB(NBB);
  RowMove rm;
  int nontrivT = 0;
  for (int it = 0; it < 4000; it++) {
    u32 row = it < 2000 ? rng() % NROWS : 0;
    if (it >= 2000) {
      do row = rng() % NROWS;
      while (trivialRow(row));
    }
    int m = UM[rng() % UM.size()];
    rowMasks(row, X1.data(), XB.data());
    rm.build(row, m, X1.data(), XB.data());
    nontrivT += rm.nh > 1;
    for (int k = 0; k < 50; k++) {
      u32 s = rng() % PERROW;
      u32 a, a1, b;
      int p;
      decode((u64)row * PERROW + s, a, a1, b, p);
      u64 d = nbr(m, a, a1, b, p);
      CHECK(d == (u64)rm.trow * PERROW + rm.slot(s), "batched neighbour differs (row %u move %d slot %u)", row, m, s);
    }
  }
  printf("index: 20,000 round trips and orbit checks; 200,000 batched neighbours = direct (%d source-move pairs had non-trivial target rows)\n", nontrivT);
}
static void countCanonical(u64& nc, u64& raw) {
  vector<u64> c(NT, 0), w(NT, 0);
  atomic<int> nontriv(0);
  par(NROWS, 1, [&](size_t r0, size_t r1, int t) {
    for (size_t row = r0; row < r1; row++) {
      if (trivialRow(row)) {
        c[t] += PERROW;
        w[t] += 192ull * PERROW;
        continue;
      }
      nontriv++;
      for (u32 s = 0; s < PERROW; s++) {
        u64 gi = (u64)row * PERROW + s;
        u32 a, a1, b;
        int p, n;
        decode(gi, a, a1, b, p);
        if (canonIdx(a, a1, b, p, &n) == gi) c[t]++, w[t] += 192 / n;
      }
    }
  });
  nc = raw = 0;
  for (int t = 0; t < NT; t++) nc += c[t], raw += w[t];
  printf("canonical slots %llu (expected %llu, Burnside), orbit-size sum %llu (expected %llu); rows with non-trivial stabiliser %d of %zu\n",
         (unsigned long long)nc, (unsigned long long)EXPECT_CLASSES, (unsigned long long)raw, (unsigned long long)EXPECT_RAW, nontriv.load(), NROWS);
  CHECK(nc == EXPECT_CLASSES && raw == EXPECT_RAW, "canonical slot count");
}
//------------------------------------------------------------------------------------------ sparse class BFS (shallow) and plain raw BFS
static void sparseBFS(int K, size_t cap, vector<u64>& cnt, vector<u64>& raw) {
  vector<vector<u64>> L(1);
  forEachGoal([&](u32 a, u32 a1, u32 b, int p) { L[0].push_back(canonIdx(a, a1, b, p)); });
  sort(L[0].begin(), L[0].end());
  L[0].erase(unique(L[0].begin(), L[0].end()), L[0].end());
  for (int d = 0; d < K; d++) {
    if (L[d].size() > cap) break;
    vector<vector<u64>> part(NT);
    par(L[d].size(), 256, [&](size_t x0, size_t x1, int t) {
      for (size_t i = x0; i < x1; i++) {
        u32 a, a1, b;
        int p;
        decode(L[d][i], a, a1, b, p);
        for (int m : UM) part[t].push_back(nbr(m, a, a1, b, p));
      }
    });
    vector<u64> n;
    for (auto& v : part) n.insert(n.end(), v.begin(), v.end()), vector<u64>().swap(v);
    sort(n.begin(), n.end());
    n.erase(unique(n.begin(), n.end()), n.end());
    vector<u64> o;
    for (u64 x : n)
      if (!binary_search(L[d].begin(), L[d].end(), x) && (d == 0 || !binary_search(L[d - 1].begin(), L[d - 1].end(), x))) o.push_back(x);
    L.push_back(o);
  }
  cnt.clear(), raw.clear();
  for (auto& l : L) {
    u64 w = 0;
    for (u64 x : l) w += weightOf(x);
    cnt.push_back(l.size()), raw.push_back(w);
  }
}
static inline u64 rawKey(const St& s) { return centreKey(s) * 2 + s.par; }
static void rawCheck(int K) {
  vector<u64> sc, sr;
  sparseBFS(min(K, 5), 30000000, sc, sr);  // class layers 0..K (K+1 layers would cost memory for nothing)
  printf("class BFS (%zu unit moves, 192 maps):\n", UM.size());
  for (size_t d = 0; d < sc.size(); d++) printf("  d=%zu classes %llu raw %llu\n", d, (unsigned long long)sc[d], (unsigned long long)sr[d]);
  CHECK((int)sc.size() > K, "class BFS too shallow for K = %d", K);
  // plain BFS over raw states, all 63 moves with metric costs (Dijkstra by layers); layers < K stored, layer K counted in 16 parts
  vector<vector<u64>> L(1);
  forEachGoal([&](u32 a, u32 a1, u32 b, int p) { L[0].push_back(rawKey(St{a, a1, b, 0, (u8)p})); });
  sort(L[0].begin(), L[0].end());
  L[0].erase(unique(L[0].begin(), L[0].end()), L[0].end());
  printf("  plain BFS d=0 raw %zu   class BFS raw %llu   %s\n", L[0].size(), (unsigned long long)sr[0], L[0].size() == sr[0] ? "AGREE" : "DIFFER");
  CHECK(L[0].size() == sr[0], "layer 0");
  auto seen = [&](u64 x, int upto) {
    for (int e = 0; e <= upto; e++)
      if (binary_search(L[e].begin(), L[e].end(), x)) return true;
    return false;
  };
  for (int d = 0; d < K; d++) {
    int parts = d + 1 == K ? 16 : 1;
    u64 total = 0;
    vector<u64> keep;
    for (int pt = 0; pt < parts; pt++) {
      vector<vector<u64>> part(NT);
      for (int c = 1; c <= 2; c++) {
        if (d + 1 - c < 0) continue;
        const vector<u64>& src = L[d + 1 - c];
        par(src.size(), 256, [&](size_t x0, size_t x1, int t) {
          for (size_t i = x0; i < x1; i++) {
            St s = unkeyCentre(src[i] / 2, St{});
            s.par = src[i] & 1;
            for (int m = 0; m < NBM; m++)
              if (moveCost(BMV[m], MET) == c) {
                u64 k = rawKey(applyMove(m, s));
                if ((int)((k * 0x9E3779B97F4A7C15ull) >> 60) % parts == pt) part[t].push_back(k);
              }
          }
        });
      }
      vector<u64> n;
      for (auto& v : part) n.insert(n.end(), v.begin(), v.end()), vector<u64>().swap(v);
      sort(n.begin(), n.end());
      n.erase(unique(n.begin(), n.end()), n.end());
      for (u64 x : n)
        if (!seen(x, d)) {
          total++;
          if (parts == 1) keep.push_back(x);
        }
    }
    if (parts == 1) L.push_back(keep);
    u64 cls = d + 1 < (int)sr.size() ? sr[d + 1] : 0;
    printf("  plain BFS d=%d raw %llu   class BFS raw %llu   %s  (%.0fs, %.2f GB)\n", d + 1, (unsigned long long)total, (unsigned long long)cls,
           total == cls ? "AGREE" : "DIFFER", el(), footprint() / 1e9);
    CHECK(total == cls, "plain and class BFS differ at depth %d", d + 1);
  }
  printf("plain BFS (63 moves, %s costs) agrees with the class BFS (%zu unit moves) at depths 0..%d\n", metricName(MET), UM.size(), K);
}
//------------------------------------------------------------------------------------------ the 2-bit table
static vector<u64> TAB;
static const u64 M55 = 0x5555555555555555ull, LASTMASK = ((1ull << ((PERROW - (WPR - 1) * 32) * 2)) - 1) & M55;
static const u64 PAT[4] = {0, M55, M55 << 1, ~0ull};
static inline int getv(u64 row, u32 s) { return __atomic_load_n(&TAB[row * WPR + s / 32], __ATOMIC_RELAXED) >> (s % 32 * 2) & 3; }
static inline int getg(u64 gi) { return getv(gi / PERROW, gi % PERROW); }
static inline bool setv(u64 row, u32 s, int v) {
  u64* p = &TAB[row * WPR + s / 32];
  int sh = s % 32 * 2;
  if ((__atomic_load_n(p, __ATOMIC_RELAXED) >> sh & 3) != 3) return false;
  u64 old = __atomic_fetch_and(p, ~((u64)(3 ^ v) << sh), __ATOMIC_RELAXED);
  int f = old >> sh & 3;
  CHECK(f == 3 || f == v, "slot overwritten (%d by %d)", f, v);
  return f == 3;
}
template<class F> static inline void scanRow(u64 row, int v, F f) {
  const u64* W = &TAB[row * WPR];
  for (u32 wi = 0; wi < WPR; wi++) {
    u64 x = __atomic_load_n(&W[wi], __ATOMIC_RELAXED) ^ PAT[v];
    u64 z = ~(x | x >> 1) & M55;
    if (wi == WPR - 1) z &= LASTMASK;
    for (; z; z &= z - 1) f(wi * 32 + __builtin_ctzll(z) / 2);
  }
}
struct Pass {
  u64 cnt = 0, raw = 0;
  vector<u64> rec;
};
static const size_t THRF = 2000, THRB = 3000;
static const u64 RECCAP = 40000000;
static atomic<u64> recCount(0);
static atomic<bool> recOver(false);
static inline void recordHit(bool record, Pass& P, u64 gi) {
  if (!record || recOver.load(memory_order_relaxed)) return;
  if (recCount.fetch_add(1, memory_order_relaxed) >= RECCAP) {
    recOver = true;
    return;
  }
  P.rec.push_back(gi);
}
static void forwardPass(int d, bool record, vector<Pass>& P) {
  int v = d % 3, nv = (d + 1) % 3;
  vector<vector<u32>> F(NT), X1(NT, vector<u32>(NA)), XB(NT, vector<u32>(NBB));
  vector<RowMove> RM(NT);
  par(NROWS, 1, [&](size_t r0, size_t r1, int t) {
    for (size_t row = r0; row < r1; row++) {
      auto& f = F[t];
      f.clear();
      scanRow(row, v, [&](u32 s) { f.push_back(s); });
      if (f.empty()) continue;
      auto hit = [&](u64 trow, u32 ts) {
        if (!setv(trow, ts, nv)) return;
        u64 gi = trow * PERROW + ts;
        P[t].cnt++;
        P[t].raw += weightOf(gi);
        recordHit(record, P[t], gi);
      };
      if (f.size() >= THRF) {
        rowMasks(row, X1[t].data(), XB[t].data());
        for (int m : UM) {
          RM[t].build(row, m, X1[t].data(), XB[t].data());
          for (u32 s : f) hit(RM[t].trow, RM[t].slot(s));
        }
      } else
        for (u32 s : f) {
          u32 a, a1, b;
          int p;
          decode(row * PERROW + s, a, a1, b, p);
          for (int m : UM) {
            u64 g = nbr(m, a, a1, b, p);
            hit(g / PERROW, g % PERROW);
          }
        }
    }
  });
}
static void backwardPass(int d, bool record, vector<Pass>& P) {
  int v = d % 3, nv = (d + 1) % 3;
  vector<vector<u32>> U(NT), X1(NT, vector<u32>(NA)), XB(NT, vector<u32>(NBB));
  vector<RowMove> RM(NT);
  par(NROWS, 1, [&](size_t r0, size_t r1, int t) {
    for (size_t row = r0; row < r1; row++) {
      auto& u = U[t];
      u.clear();
      bool triv = trivialRow(row);
      scanRow(row, 3, [&](u32 s) {
        if (triv || isCanon(row * PERROW + s)) u.push_back(s);
      });
      if (u.empty()) continue;
      auto found = [&](u32 s) {
        CHECK(setv(row, s, nv), "backward set");
        u64 gi = row * PERROW + s;
        P[t].cnt++;
        P[t].raw += weightOf(gi);
        recordHit(record, P[t], gi);
      };
      if (u.size() >= THRB) {
        rowMasks(row, X1[t].data(), XB[t].data());
        for (int m : UM) {
          if (u.empty()) break;
          RM[t].build(row, m, X1[t].data(), XB[t].data());
          for (size_t i = 0; i < u.size();) {
            if (getv(RM[t].trow, RM[t].slot(u[i])) == v) {
              found(u[i]);
              u[i] = u.back();
              u.pop_back();
            } else
              i++;
          }
        }
      } else
        for (u32 s : u) {
          u32 a, a1, b;
          int p;
          decode(row * PERROW + s, a, a1, b, p);
          for (int m : UM)
            if (getg(nbr(m, a, a1, b, p)) == v) {
              found(s);
              break;
            }
        }
    }
  });
}
static void saveVec(const string& p, const void* data, size_t bytes) {
  FILE* f = fopen((p + ".new").c_str(), "wb");
  CHECK(f, "cannot open %s", p.c_str());
  const char* c = (const char*)data;
  for (size_t o = 0; o < bytes;) {
    size_t n = min<size_t>(1 << 26, bytes - o);
    CHECK(fwrite(c + o, 1, n, f) == n, "write %s", p.c_str());
    o += n;
  }
  CHECK(!fclose(f) && !rename((p + ".new").c_str(), p.c_str()), "close/rename %s", p.c_str());
}
static bool loadVec(const string& p, void* data, size_t bytes) {
  FILE* f = fopen(p.c_str(), "rb");
  if (!f) return false;
  char* c = (char*)data;
  bool ok = true;
  for (size_t o = 0; o < bytes && ok;) {
    size_t n = min<size_t>(1 << 26, bytes - o);
    ok = fread(c + o, 1, n, f) == n;
    o += n;
  }
  ok = ok && fgetc(f) == EOF;
  fclose(f);
  return ok;
}
static string tabPath() { return DIR + "/stage1p_" + TAG + ".tab"; }
static string snapPath(int L) { return DIR + "/le" + to_string(L) + ".bits"; }
static void writeLayers(const string& p, const vector<u64>& C, const vector<u64>& W) {
  FILE* f = fopen((p + ".new").c_str(), "w");
  CHECK(f, "cannot write %s", p.c_str());
  fprintf(f, "depth %zu\n", C.size() - 1);
  for (size_t d = 0; d < C.size(); d++) fprintf(f, "%zu %llu %llu\n", d, (unsigned long long)C[d], (unsigned long long)W[d]);
  CHECK(!fclose(f) && !rename((p + ".new").c_str(), p.c_str()), "rename %s", p.c_str());
}
static bool readLayers(const string& p, vector<u64>& C, vector<u64>& W) {
  FILE* f = fopen(p.c_str(), "r");
  if (!f) return false;
  size_t D;
  bool ok = fscanf(f, "depth %zu", &D) == 1;
  C.assign(D + 1, 0), W.assign(D + 1, 0);
  for (size_t d = 0; d <= D && ok; d++) {
    size_t e;
    unsigned long long c, w;
    ok = fscanf(f, "%zu %llu %llu", &e, &c, &w) == 3 && e == d;
    C[d] = c, W[d] = w;
  }
  fclose(f);
  return ok;
}
// the visited set (distance <= the current depth) as 1 bit per slot; returns the number of set bits and their orbit-size sum
static void writeSnap(const string& p, u64& pop, u64& rawPop) {
  FILE* f = fopen((p + ".new").c_str(), "wb");
  CHECK(f, "cannot open %s", p.c_str());
  const size_t CH = 256;
  vector<u64> buf(CH * BPR);
  pop = rawPop = 0;
  for (size_t r0 = 0; r0 < NROWS; r0 += CH) {
    size_t r1 = min(NROWS, r0 + CH);
    vector<u64> pc(NT, 0), pw(NT, 0);
    par(r1 - r0, 1, [&](size_t a, size_t b, int t) {
      for (size_t i = a; i < b; i++) {
        u64 row = r0 + i;
        u64* o = &buf[i * BPR];
        memset(o, 0, BPR * 8);
        const u64* W = &TAB[row * WPR];
        bool triv = trivialRow(row);
        for (u32 wi = 0; wi < WPR; wi++) {
          u64 x = W[wi];
          u64 z = ~(x & x >> 1) & M55;  // value != 3
          if (wi == WPR - 1) z &= LASTMASK;
          for (; z; z &= z - 1) {
            u32 s = wi * 32 + __builtin_ctzll(z) / 2;
            o[s >> 6] |= 1ull << (s & 63);
            pc[t]++;
            pw[t] += triv ? 192 : weightOf(row * PERROW + s);
          }
        }
      }
    });
    for (int t = 0; t < NT; t++) pop += pc[t], rawPop += pw[t];
    size_t n = (r1 - r0) * BPR;
    CHECK(fwrite(buf.data(), 8, n, f) == n, "write %s", p.c_str());
  }
  CHECK(!fclose(f) && !rename((p + ".new").c_str(), p.c_str()), "close/rename %s", p.c_str());
}
static void build() {
  mkdir(DIR.c_str(), 0755);
  int SNAP = getenv("S1P_SNAP") ? atoi(getenv("S1P_SNAP")) : -1;
  int REC = getenv("S1P_REC") ? atoi(getenv("S1P_REC")) : 10;
  u64 NC, NRAW;
  countCanonical(NC, NRAW);
  vector<u64> sc, sr;
  sparseBFS(5, 3000000, sc, sr);
  printf("class BFS to depth %zu for the cross-check (%.0fs)\n", sc.size() - 1, el());
  size_t NW = NROWS * (size_t)WPR;
  TAB.assign(NW, ~0ull);
  printf("table: %zu rows x %u slots (%u words per row), %.3f GB; goal %s (%llu raw states); snapshot after layer %d; record layers >= %d\n",
         NROWS, PERROW, WPR, NW * 8 / 1e9, TAG.c_str(), (unsigned long long)GOALRAW, SNAP, REC);
  vector<u64> C, W;
  string ck = DIR + "/stage1p_" + TAG + ".ckpt";
  if (readLayers(ck + ".txt", C, W) && loadVec(ck + "_" + to_string(C.size() - 1) + ".bin", TAB.data(), NW * 8))
    printf("resumed from the checkpoint after depth %zu\n", C.size() - 1);
  else {
    C.assign(1, 0), W.assign(1, 0);
    forEachGoal([&](u32 a, u32 a1, u32 b, int p) {
      u64 gi = canonIdx(a, a1, b, p);
      if (setv(gi / PERROW, gi % PERROW, 0)) C[0]++, W[0] += weightOf(gi);
    });
  }
  CHECK(W[0] == GOALRAW, "goal layer raw %llu, expected %llu", (unsigned long long)W[0], (unsigned long long)GOALRAW);
  CHECK(C[0] == sc[0] && W[0] == sr[0], "goal layer differs from the class BFS");
  auto snap = [&]() {
    int D = C.size() - 1;
    u64 pop, rp, want = 0, wantRaw = 0;
    for (int d = 0; d <= D; d++) want += C[d], wantRaw += W[d];
    double t1 = el();
    writeSnap(snapPath(SNAP), pop, rp);
    printf("      snapshot %s: %llu classes (raw %llu) at distance <= %d; layer sums %llu (raw %llu)  %s  (%.0fs)\n", snapPath(SNAP).c_str(),
           (unsigned long long)pop, (unsigned long long)rp, D, (unsigned long long)want, (unsigned long long)wantRaw,
           pop == want && rp == wantRaw ? "AGREE" : "DIFFER", el() - t1);
    CHECK(pop == want && rp == wantRaw, "snapshot count");
  };
  if (SNAP == (int)C.size() - 1) {
    FILE* f = fopen(snapPath(SNAP).c_str(), "rb");
    if (f) fclose(f);
    else snap();
  }
  for (;;) {
    int D = C.size() - 1;
    u64 vis = 0;
    for (u64 c : C) vis += c;
    u64 unv = NC - vis;
    if (!unv) break;
    bool back = unv < 2 * C[D];
    bool record = D + 1 >= REC;
    recCount = 0;
    recOver = false;
    vector<Pass> P(NT);
    double t0 = el();
    (back ? backwardPass : forwardPass)(D, record, P);
    u64 c = 0, w = 0;
    vector<u64> rec;
    for (auto& p : P) c += p.cnt, w += p.raw;
    if (record && !recOver)
      for (auto& p : P) rec.insert(rec.end(), p.rec.begin(), p.rec.end()), vector<u64>().swap(p.rec);
    P.clear();
    CHECK(c > 0, "%llu classes unreached but layer %d is empty", (unsigned long long)unv, D + 1);
    C.push_back(c), W.push_back(w);
    printf("d=%2d  classes %12llu  raw %16llu  (%s pass %.0fs, total %.0fs, %.2f GB)\n", D + 1, (unsigned long long)c, (unsigned long long)w,
           back ? "backward" : "forward", el() - t0, el(), footprint() / 1e9);
    if (D + 1 < (int)sc.size()) {
      CHECK(c == sc[D + 1] && w == sr[D + 1], "table layer %d differs from the class BFS (%llu vs %llu)", D + 1, (unsigned long long)c,
            (unsigned long long)sc[D + 1]);
      printf("      = class BFS layer %d\n", D + 1);
    }
    if (record) {
      if (recOver) printf("      layer %d has more than %llu classes: not recorded\n", D + 1, (unsigned long long)RECCAP);
      else {
        CHECK(rec.size() == c, "recorded %zu of %llu", rec.size(), (unsigned long long)c);
        sort(rec.begin(), rec.end());
        saveVec(DIR + "/layer_" + to_string(D + 1) + ".bin", rec.data(), rec.size() * 8);
        printf("      recorded layer_%d.bin\n", D + 1);
      }
    }
    vector<u64>().swap(rec);
    if (D + 1 == SNAP) snap();
    if (el() - t0 > 30 || D + 1 >= 9) {
      double t1 = el();
      saveVec(ck + "_" + to_string(D + 1) + ".bin", TAB.data(), NW * 8);
      vector<u64> oc, ow;
      bool had = readLayers(ck + ".txt", oc, ow);
      writeLayers(ck + ".txt", C, W);
      if (had && oc.size() != C.size()) remove((ck + "_" + to_string(oc.size() - 1) + ".bin").c_str());
      printf("      checkpoint written (%.0fs)\n", el() - t1);
    }
  }
  if (SNAP > (int)C.size() - 1) snap();  // the snapshot depth is beyond the diameter: every class
  u64 tc = 0, tw = 0;
  for (size_t d = 0; d < C.size(); d++) tc += C[d], tw += W[d];
  printf("TOTAL classes %llu (expected %llu), raw %llu (expected %llu), diameter %zu\n", (unsigned long long)tc, (unsigned long long)NC,
         (unsigned long long)tw, (unsigned long long)NRAW, C.size() - 1);
  CHECK(tc == NC && tw == NRAW, "totals");
  for (size_t d = 0; d < C.size(); d++) printf("  d=%2zu  %.6f%% of raw states\n", d, 100.0 * W[d] / tw);
  saveVec(tabPath(), TAB.data(), NW * 8);
  writeLayers(DIR + "/layers.txt", C, W);
  vector<u64> oc, ow;
  if (readLayers(ck + ".txt", oc, ow)) remove((ck + "_" + to_string(oc.size() - 1) + ".bin").c_str()), remove((ck + ".txt").c_str());
  printf("saved %s and layers.txt (%.0fs)\n", tabPath().c_str(), el());
}
static void loadTable() {
  size_t NW = NROWS * (size_t)WPR;
  TAB.assign(NW, 0);
  CHECK(loadVec(tabPath(), TAB.data(), NW * 8), "cannot load %s (run build first)", tabPath().c_str());
}
static int walkDown(St s, vector<int>* path = nullptr) {
  int v = getg(canonIdx(s.a, s.a1, s.b, s.par)), steps = 0;
  CHECK(v != 3, "unvisited slot");
  while (!isTarget(s.a, s.a1, s.b, s.par)) {
    int w = (v + 2) % 3;
    bool ok = false;
    for (int m : UM) {
      St u = applyMove(m, s);
      if (getg(canonIdx(u.a, u.a1, u.b, u.par)) == w) {
        s = u, v = w, ok = true;
        if (path) path->push_back(m);
        break;
      }
    }
    CHECK(ok && ++steps <= 30, "descent failed");
  }
  CHECK(v == 0, "target slot value %d", v);
  return steps;
}
//------------------------------------------------------------------------------------------ IDA* (all 63 moves, metric costs)
// lower bounds: p12 and c0 goals project onto T1's goal (pair A on an axis in P12) and PM's goal (pairs on axes, par 0); the zeta goal
// only onto "pair A on an axis" (table TA over the 8-sets of a)
static vector<u8> TA;
static void buildTA() {
  TA.assign(BINOM[24][8], 255);
  vector<size_t> g{rankSet(RLs), rankSet(UDs), rankSet(FBs)};
  vector<double> lay = byteBFS(TA, g, [&](size_t i, int c, auto push) {
    u32 a = U8[i];
    for (int m = 0; m < NBM; m++)
      if (moveCost(BMV[m], MET) == c) push(rankSet(MX[m](a)));
  });
  printf("pair A onto an axis (%s), layers over 8-sets:", metricName(MET));
  for (double x : lay) printf(" %.0f", x);
  printf("\n");
}
static inline int hGoal(const St& s) { return GOAL >= 2 ? TA[rankSet(s.a)] : max(h1(s), hPM(s)); }
struct IDA {
  bool dfs(const St& s, int g, int bound, int lastAx, int lastBlk) {
    if (isTarget(s.a, s.a1, s.b, s.par)) return true;
    for (int m : MV) {
      const BM& b = BMV[m];
      int blk = b.i * 4 + b.j;
      if (b.ax == lastAx && blk <= lastBlk) continue;
      int c = moveCost(b, MET);
      if (g + c > bound) continue;
      St u = applyMove(m, s);
      if (g + c + hGoal(u) > bound) continue;
      if (dfs(u, g + c, bound, b.ax, blk)) return true;
    }
    return false;
  }
  int solve(const St& s) {
    for (int bound = hGoal(s);; bound++)
      if (dfs(s, 0, bound, -1, -1)) return bound;
  }
};
static vector<u64> loadLayer(int d) {
  string p = DIR + "/layer_" + to_string(d) + ".bin";
  FILE* f = fopen(p.c_str(), "rb");
  vector<u64> v;
  if (!f) return v;
  fseek(f, 0, SEEK_END);
  size_t n = ftell(f) / 8;
  fseek(f, 0, SEEK_SET);
  v.resize(n);
  CHECK(fread(v.data(), 8, n, f) == n, "read %s", p.c_str());
  fclose(f);
  return v;
}
static void verify(long N, long deepN, int L) {
  if (GOAL >= 2) buildTA();
  else loadOrBuild(MET, true, false);
  loadTable();
  vector<u64> C, W;
  CHECK(readLayers(DIR + "/layers.txt", C, W), "layers.txt");
  vector<u64> SB;  // the snapshot, if asked for
  if (L >= 0) {
    SB.assign(NROWS * (size_t)BPR, 0);
    CHECK(loadVec(snapPath(L), SB.data(), SB.size() * 8), "cannot load %s", snapPath(L).c_str());
  }
  auto snapBit = [&](u64 gi) { u64 row = gi / PERROW, s = gi % PERROW; return (int)(SB[row * BPR + (s >> 6)] >> (s & 63) & 1); };
  vector<array<long, 32>> hist(NT);
  for (auto& h : hist) h.fill(0);
  atomic<long> bad(0), badSnap(0);
  par(N, 1, [&](size_t z0, size_t z1, int t) {
    for (size_t z = z0; z < z1; z++) {
      mt19937_64 rng(777 * (z + 1));
      St s = randomState(rng);
      IDA I;
      int di = I.solve(s), dt = walkDown(s);
      hist[t][di]++;
      if (di != dt) bad++, printf("MISMATCH state %zu: IDA* %d table %d\n", z, di, dt);
      if (L >= 0 && snapBit(canonIdx(s.a, s.a1, s.b, s.par)) != (di <= L)) badSnap++, printf("SNAPSHOT MISMATCH state %zu: IDA* %d\n", z, di);
    }
  });
  array<long, 32> H{};
  for (auto& h : hist)
    for (int d = 0; d < 32; d++) H[d] += h[d];
  u64 tw = 0;
  for (u64 w : W) tw += w;
  printf("random states: %ld, mismatches %ld, snapshot mismatches %ld%s   (d: sampled share vs table share)\n", N, bad.load(), badSnap.load(),
         L >= 0 ? "" : " (no snapshot given)");
  for (int d = 0; d < 32; d++)
    if (H[d] || (d < (int)W.size() && W[d] * 1e6 > tw))
      printf("  d=%2d  %7ld  %8.4f%%   table %8.4f%%\n", d, H[d], 100.0 * H[d] / N, d < (int)W.size() ? 100.0 * W[d] / tw : 0.0);
  int checked = 0;
  for (int d = (int)C.size() - 1; d >= 0 && checked < 2; d--) {
    vector<u64> Ld = loadLayer(d);
    if (Ld.empty()) continue;
    CHECK(Ld.size() == C[d], "layer %d list has %zu entries, expected %llu", d, Ld.size(), (unsigned long long)C[d]);
    checked++;
    long n = min<long>(deepN, Ld.size());
    atomic<long> bd(0), bs(0);
    par(n, 1, [&](size_t z0, size_t z1, int) {
      for (size_t z = z0; z < z1; z++) {
        u64 gi = Ld[n == (long)Ld.size() ? z : (z * 2654435761ull) % Ld.size()];
        St s{};
        int p;
        decode(gi, s.a, s.a1, s.b, p);
        s.par = p;
        IDA I;
        int di = I.solve(s);
        if (di != d || walkDown(s) != d) bd++;
        if (L >= 0 && snapBit(gi) != (d <= L)) bs++;
      }
    });
    printf("depth-%d classes: %ld of %zu representatives checked by IDA*, mismatches %ld, snapshot mismatches %ld\n", d, n, Ld.size(), bd.load(),
           bs.load());
    bad += bd;
    badSnap += bs;
  }
  // classes beyond the snapshot depth (uniform over classes, by rejection): IDA* must exceed L and equal the table's walk
  if (L >= 0 && deepN > 0) {
    vector<array<long, 32>> hd(NT);
    for (auto& h : hd) h.fill(0);
    atomic<long> bd(0);
    par(deepN, 1, [&](size_t z0, size_t z1, int t) {
      for (size_t z = z0; z < z1; z++) {
        mt19937_64 rng(4242 * (z + 1));
        u64 gi;
        for (;;) {
          gi = rng() % (NROWS * (u64)PERROW);
          if (getg(gi) != 3 && !snapBit(gi)) break;
        }
        St s{};
        int p;
        decode(gi, s.a, s.a1, s.b, p);
        s.par = p;
        IDA I;
        int di = I.solve(s), dt = walkDown(s);
        hd[t][di]++;
        if (di != dt || di <= L) bd++, printf("DEEP MISMATCH class %llu: IDA* %d table %d (L = %d)\n", (unsigned long long)gi, di, dt, L);
      }
    });
    printf("classes beyond distance %d (uniform by rejection): %ld checked by IDA*, mismatches %ld; IDA* distances:", L, deepN, bd.load());
    for (int d = 0; d < 32; d++) {
      long n = 0;
      for (auto& h : hd) n += h[d];
      if (n) printf(" %d:%ld", d, n);
    }
    printf("\n");
    bad += bd;
  }
  printf("VERIFY %s\n", bad || badSnap ? "FAILED" : "PASSED");
}
int main(int ac, char** av) {
  CHECK(ac >= 4, "usage: s1p_metric SSTM|OBTM|BTM p12|c0|zeta|zetac|zg unittest | rawcheck K | build | verify N [deepN] [L]");
  if (const char* e = getenv("M12_THREADS")) NT = atoi(e);
  setvbuf(stdout, 0, _IOLBF, 0);
  startWatchdog();
  string mode = av[3];
  setup(av[1], av[2]);
  printf("s1p_metric %s: %s, goal %s, %zu unit moves, %d threads, memory cap %.2f GB, data %s\n", mode.c_str(), metricName(MET), TAG.c_str(),
         UM.size(), NT, MEMCAP / 1e9, DIR.c_str());
  if (mode == "unittest") {
    unitTest();
    u64 nc, raw;
    countCanonical(nc, raw);
  } else if (mode == "rawcheck") rawCheck(ac > 4 ? atoi(av[4]) : 3);
  else if (mode == "build") build();
  else if (mode == "verify") verify(ac > 4 ? atol(av[4]) : 10000, ac > 5 ? atol(av[5]) : 200, ac > 6 ? atoi(av[6]) : -1);
  else die("unknown mode %s", mode.c_str());
  printf("done (%.0fs, peak footprint now %.2f GB)\n", el(), footprint() / 1e9);
}
