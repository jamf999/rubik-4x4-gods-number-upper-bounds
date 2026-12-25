// stage1p_table.cpp -- EXACT OBTM distance table of the parity-aware stage 1' ("coarse centres"), and the route-switching scan of its
// deepest classes.  Uses only the headers m12_*.h and ../up4.h.
//
// STATE (a, a1, b, par) of m12_common.h's coordinate: a = pair-A centre spots (8 of 24), a1 = colour-B spots (4 of a), b = pair-B spots (8 of
// the other 16), par = wing permutation sign.  TARGET (72 states): a on an axis with a1 in that axis's 12-pattern orbit (stage 1's P12),
// b on another axis, par = 0.  Raw states 735,471 x 70 x 12,870 x 2 = 1,325,171,647,800.
//
// UNIT MOVES.  Every OBTM cost-2 move is two cost-1 moves times a whole-cube rotation ([1,1] = [0,1][0,0]^-1, [2,2] = [2,3][3,3]^-1,
// [1,2] = rotation [3,3]^-1 [0,0]^-1 on the same axis).  The target is rotation invariant and rotations move to the end of a word (the
// cost-1 moves are closed under conjugation by rotations), so the OBTM distance is the plain BFS distance over the 36 cost-1 moves
// (blocks [0,0], [3,3], [0,1], [2,3]).  unittest checks these three facts on the move tables; rawcheck and verify compare with searches
// that use all 63 moves with OBTM costs.
//
// SYMMETRY.  Classes under 192 maps: the 48 cube symmetries x renaming the colours of pair A (ac) x exchanging pairs B and C (bc); each
// keeps the target and maps cost-1 moves to cost-1 moves (unittest).  Index: row = a up to the 48 symmetries (the rows of m12_tables.h's PM, 15,582);
// a1 normalised by ac to contain the lowest spot of a (35 values); b normalised by bc to contain the lowest spot outside a (6,435); par.
// The canonical slot of a class is the least (a1, b) index over the row's stabiliser.  Rows are padded to whole 64-bit words.
// 2 bits per slot: 3 = unvisited, else (distance mod 3).  A neighbour of a state at distance d is at d-1, d or d+1, so mod 3 suffices;
// the exact distance of a state is the length of the walk that always steps to a neighbour of value (v - 1) mod 3.
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/stage1p_table" stage1p_table.cpp
//   "$TMPDIR/stage1p_table" unittest           (light)  move facts, group, index round trip, batched = direct, canonical slot count
//   "$TMPDIR/stage1p_table" rawcheck <K>       (light)  plain BFS (63 moves, OBTM costs, no symmetry) vs class BFS, depth <= K (the log has K = 5)
//   M12_MEMCAP=4000000000 M12_THREADS=6 nice -n 10 "$TMPDIR/stage1p_table" build      (heavy, 1.76 GB) checkpoints, resumes
//   M12_MEMCAP=4000000000 M12_THREADS=6 nice -n 10 "$TMPDIR/stage1p_table" verify <N> (2.3 GB) IDA* (all 63 moves) vs table on N states
//   "$TMPDIR/stage1p_table" scan               (light)  route switching for every class at distance >= 12; writes uncovered.txt
// Files go to S1P_DIR (default "$CUBE_DATA/stage1p_obtm").  The small tables T1 and PM: see m12_tables.h.
// The scan is not needed for the proof in the paper: rowcert.cpp certifies every class at distance 12.
#include "m12_tables.h"

static const int MET = 1;  // OBTM
static const u32 NA = 35, NBB = 6435, PERROW = NA * NBB * 2, WPR = (PERROW + 31) / 32;
static const u64 EXPECT_CLASSES = 6902491710ull, EXPECT_RAW = 1325171647800ull;
static u32 AXM[3];
static vector<u32> P12X[3];
static vector<int> UM, MV;  // the 36 unit moves; all 63 moves sorted by axis (for IDA*)
static vector<u32> U3of7, U7of15;
static size_t NROWS;
static string DIR;

static inline int axisOf(u32 m) { return m == AXM[2] ? 2 : m == AXM[1] ? 1 : m == AXM[0] ? 0 : -1; }
static bool isTarget(u32 a, u32 a1, u32 b, int p) {
  if (p) return false;
  int x = axisOf(a);
  if (x < 0) return false;
  int y = axisOf(b);
  if (y < 0 || y == x) return false;
  for (u32 q : P12X[x])
    if (q == a1) return true;
  return false;
}
//------------------------------------------------------------------------------------------ index
static inline u32 keyOf(u32 A, u32 cA, u32 lA, u32 lC, u32 x1, u32 xb) {
  if (!(x1 & lA)) x1 ^= A;
  if (!(xb & lC)) xb ^= cA;
  return rankSet(pext24(x1, A) >> 1) * NBB + rankSet(pext24(xb, cA) >> 1);
}
// global index row * PERROW + slot of the class of (a, a1, b, p); ties = number of row-stabiliser elements reaching the least key
// (= the order of the class's stabiliser in the 192-group, so the orbit has 192 / ties raw states)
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
// neighbours of every slot of one source row under one move, as tables (the target row is the same for the whole source row)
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
static vector<St> targets() {
  vector<St> v;
  for (int x = 0; x < 3; x++)
    for (u32 p : P12X[x])
      for (int y = 0; y < 3; y++)
        if (y != x) v.push_back({AXM[x], p, AXM[y], 0, 0});
  return v;
}
static void setup(bool pmRows = true) {
  initGeometry();
  initUnrank();
  AXM[0] = RLs, AXM[1] = UDs, AXM[2] = FBs;
  for (int x = 0; x < 3; x++) {
    set<u32> s;
    for (int q = 0; q < 48; q++)
      if (SDET[q] == 1 && SX[q](FBs) == AXM[x])
        for (u32 p : P12) s.insert(SX[q](p));
    P12X[x].assign(s.begin(), s.end());
    CHECK(P12X[x].size() == 12, "P12 on axis %d", x);
  }
  for (int m = 0; m < NBM; m++)
    if (moveCost(BMV[m], MET) == 1) UM.push_back(m);
  CHECK(UM.size() == 36, "unit moves %zu", UM.size());
  for (int a = 0; a < 3; a++)
    for (int m = 0; m < NBM; m++)
      if (BMV[m].ax == a) MV.push_back(m);
  U3of7 = unrankList(7, 3);
  U7of15 = unrankList(15, 7);
  CHECK(U3of7.size() == NA && U7of15.size() == NBB, "unrank lists");
  if (pmRows) PMI.init();
  NROWS = PMI.rowRank.size();
  CHECK(NROWS == 15582, "rows %zu", NROWS);
  DIR = getenv("S1P_DIR") ? string(getenv("S1P_DIR")) : cubeData("stage1p_obtm");
}
static u32 posMap(const MT& t, int i) { return __builtin_ctz(t(1u << i)); }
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
  // (1) every cost-2 move = rotation o unit o unit
  int c2 = 0;
  for (int m = 0; m < NBM; m++) {
    if (moveCost(BMV[m], MET) != 2) continue;
    c2++;
    bool found = false;
    for (int u1 : UM)
      for (int u2 : UM)
        for (int qi = -1; qi < 24 && !found; qi++) {
          bool ok = true;
          for (auto& s : R) {
            St t = applyMove(u2, applyMove(u1, s));
            if (qi >= 0) t = rotSt(rot[qi], t);
            if (!same(t, applyMove(m, s))) { ok = false; break; }
          }
          found |= ok;
        }
    CHECK(found, "cost-2 move %d is not rotation o unit o unit", m);
  }
  CHECK(c2 == 27, "cost-2 moves %d", c2);
  // (2) unit moves are closed under conjugation by rotations (positions of centres and wings, wing sign)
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
  // (3) the 192 maps keep the target and map unit moves to unit moves (w ignored)
  vector<St> T = targets();
  CHECK(T.size() == 72, "targets");
  set<tuple<u32, u32, u32, int>> TS;
  for (auto& t : T) TS.insert({t.a, t.a1, t.b, t.par});
  int ng = 0;
  for (int g = 0; g < 48; g++)
    for (int f = 0; f < 4; f++) {
      Sym y{g, (bool)(f & 1), (bool)(f & 2), false};
      for (auto& t : T) {
        St u = applySym(y, t);
        CHECK(TS.count({u.a, u.a1, u.b, u.par}), "map (%d,%d) moves a target out", g, f);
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
  printf("move facts: 27 cost-2 moves = rotation o unit o unit; unit moves closed under the 24 rotations; %d maps keep target and unit moves\n", ng);
  // (4) index round trip: canonIdx(decode(canonIdx(s))) = canonIdx(s), and the decoded state is in the orbit of s
  for (int it = 0; it < 20000; it++) {
    St s = randomState(rng);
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
    CHECK(isTarget(s.a, s.a1, s.b, s.par) == isTarget(a, a1, b, p), "target not a class property");
  }
  // (5) batched neighbour tables = direct canonical neighbours, on trivial and non-trivial source and target rows
  vector<u32> X1(NA), XB(NBB);
  RowMove rm;
  int nontrivT = 0;
  for (int it = 0; it < 4000; it++) {
    u32 row = it < 2000 ? rng() % NROWS : 0;
    if (it >= 2000) {
      do row = rng() % NROWS;
      while (trivialRow(row));
    }
    int m = UM[rng() % 36];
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
// exact number of canonical slots and the sum of orbit sizes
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
static void sparseBFS(int K, vector<u64>& cnt, vector<u64>& raw) {
  vector<vector<u64>> L(1);
  for (auto& t : targets()) L[0].push_back(canonIdx(t.a, t.a1, t.b, t.par));
  sort(L[0].begin(), L[0].end());
  L[0].erase(unique(L[0].begin(), L[0].end()), L[0].end());
  for (int d = 0; d < K; d++) {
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
  sparseBFS(min(K + 1, 5), sc, sr);
  printf("class BFS (36 unit moves, 192 maps):\n");
  for (size_t d = 0; d < sc.size(); d++) printf("  d=%zu classes %llu raw %llu\n", d, (unsigned long long)sc[d], (unsigned long long)sr[d]);
  // plain BFS over raw states, all 63 moves with OBTM costs (Dijkstra by layers); layers < K stored, layer K counted in parts
  vector<vector<u64>> L(1);
  for (auto& t : targets()) L[0].push_back(rawKey(t));
  sort(L[0].begin(), L[0].end());
  L[0].erase(unique(L[0].begin(), L[0].end()), L[0].end());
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
  printf("plain BFS (63 moves, OBTM costs) agrees with the class BFS (36 unit moves) at depths 0..%d\n", K);
}
//------------------------------------------------------------------------------------------ the 2-bit table
static vector<u64> TAB;
static const u64 M55 = 0x5555555555555555ull, LASTMASK = ((1ull << ((PERROW - (WPR - 1) * 32) * 2)) - 1) & M55;
static const u64 PAT[4] = {0, M55, M55 << 1, ~0ull};
static inline int getv(u64 row, u32 s) { return __atomic_load_n(&TAB[row * WPR + s / 32], __ATOMIC_RELAXED) >> (s % 32 * 2) & 3; }
static inline int getg(u64 gi) { return getv(gi / PERROW, gi % PERROW); }
static inline bool setv(u64 row, u32 s, int v) {  // unvisited -> v; true if this call made the change
  u64* p = &TAB[row * WPR + s / 32];
  int sh = s % 32 * 2;
  if ((__atomic_load_n(p, __ATOMIC_RELAXED) >> sh & 3) != 3) return false;
  u64 old = __atomic_fetch_and(p, ~((u64)(3 ^ v) << sh), __ATOMIC_RELAXED);
  int f = old >> sh & 3;
  CHECK(f == 3 || f == v, "slot overwritten (%d by %d)", f, v);
  return f == 3;
}
// slots of a row whose value is v (mask of even bit positions per word)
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
        if (record) P[t].rec.push_back(gi);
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
        if (record) P[t].rec.push_back(gi);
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
static string tabPath() { return DIR + "/stage1p_OBTM.tab"; }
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
static void build() {
  mkdir(DIR.c_str(), 0755);
  u64 NC, NRAW;
  countCanonical(NC, NRAW);
  vector<u64> sc, sr;
  sparseBFS(5, sc, sr);
  printf("class BFS to depth 5 for the cross-check (%.0fs)\n", el());
  size_t NW = NROWS * (size_t)WPR;
  TAB.assign(NW, ~0ull);
  printf("table: %zu rows x %u slots (%u words per row), %.3f GB\n", NROWS, PERROW, WPR, NW * 8 / 1e9);
  vector<u64> C, W;
  string ck = DIR + "/stage1p_OBTM.ckpt";
  if (readLayers(ck + ".txt", C, W) && loadVec(ck + "_" + to_string(C.size() - 1) + ".bin", TAB.data(), NW * 8))
    printf("resumed from the checkpoint after depth %zu\n", C.size() - 1);
  else {
    C.assign(1, 0), W.assign(1, 0);
    for (auto& t : targets()) {
      u64 gi = canonIdx(t.a, t.a1, t.b, t.par);
      if (setv(gi / PERROW, gi % PERROW, 0)) C[0]++, W[0] += weightOf(gi);
    }
  }
  CHECK(W[0] == 72, "the 72 targets");
  for (;;) {
    int D = C.size() - 1;
    u64 vis = 0;
    for (u64 c : C) vis += c;
    u64 unv = NC - vis;
    if (!unv) break;
    bool back = unv < 2 * C[D];
    bool record = D + 1 >= 12;
    vector<Pass> P(NT);
    double t0 = el();
    (back ? backwardPass : forwardPass)(D, record, P);
    u64 c = 0, w = 0;
    vector<u64> rec;
    for (auto& p : P) c += p.cnt, w += p.raw, rec.insert(rec.end(), p.rec.begin(), p.rec.end());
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
      sort(rec.begin(), rec.end());
      saveVec(DIR + "/layer_" + to_string(D + 1) + ".bin", rec.data(), rec.size() * 8);
    }
    if (el() - t0 > 30 || D + 1 >= 9) {  // checkpoint: table first, then the pointer, then drop the older table
      double t1 = el();
      saveVec(ck + "_" + to_string(D + 1) + ".bin", TAB.data(), NW * 8);
      vector<u64> oc;
      vector<u64> ow;
      bool had = readLayers(ck + ".txt", oc, ow);
      writeLayers(ck + ".txt", C, W);
      if (had && oc.size() != C.size()) remove((ck + "_" + to_string(oc.size() - 1) + ".bin").c_str());
      printf("      checkpoint written (%.0fs)\n", el() - t1);
    }
  }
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
// exact distance by descent; the path of moves is returned in 'path' if given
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
//------------------------------------------------------------------------------------------ IDA* (all 63 moves, OBTM costs)
static inline int hAware(const St& s) { return max(h1(s), hPM(s)); }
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
      if (g + c + hAware(u) > bound) continue;
      if (dfs(u, g + c, bound, b.ax, blk)) return true;
    }
    return false;
  }
  int solve(const St& s) {
    for (int bound = hAware(s);; bound++)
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
static void verify(long N, long deepN) {
  loadOrBuild(MET, true, false);
  loadTable();
  vector<u64> C, W;
  CHECK(readLayers(DIR + "/layers.txt", C, W), "layers.txt");
  vector<array<long, 32>> hist(NT);
  for (auto& h : hist) h.fill(0);
  atomic<long> bad(0);
  par(N, 1, [&](size_t z0, size_t z1, int t) {
    for (size_t z = z0; z < z1; z++) {
      mt19937_64 rng(777 * (z + 1));
      St s = randomState(rng);
      IDA I;
      int di = I.solve(s), dt = walkDown(s);
      hist[t][di]++;
      if (di != dt) bad++, printf("MISMATCH state %zu: IDA* %d table %d\n", z, di, dt);
    }
  });
  array<long, 32> H{};
  for (auto& h : hist)
    for (int d = 0; d < 32; d++) H[d] += h[d];
  u64 tw = 0;
  for (u64 w : W) tw += w;
  printf("random states: %ld, mismatches %ld   (d: sampled share vs table share)\n", N, bad.load());
  for (int d = 0; d < 32; d++)
    if (H[d] || (d < (int)W.size() && W[d] * 1e6 > tw)) printf("  d=%2d  %7ld  %8.4f%%   table %8.4f%%\n", d, H[d], 100.0 * H[d] / N, d < (int)W.size() ? 100.0 * W[d] / tw : 0.0);
  // the deepest classes: IDA* from their representatives must give the table depth
  for (int d = (int)C.size() - 1; d >= 12; d--) {
    vector<u64> L = loadLayer(d);
    long n = min<long>(deepN, L.size());
    atomic<long> bd(0);
    par(n, 1, [&](size_t z0, size_t z1, int) {
      for (size_t z = z0; z < z1; z++) {
        u64 gi = L[(z * 2654435761ull) % L.size()];
        St s{};
        int p;
        decode(gi, s.a, s.a1, s.b, p);
        s.par = p;
        IDA I;
        int di = I.solve(s);
        if (di != d || walkDown(s) != d) bd++;
      }
    });
    printf("depth-%d classes: %ld representatives checked by IDA*, mismatches %ld\n", d, n, bd.load());
    bad += bd;
  }
  printf("VERIFY %s\n", bad ? "FAILED" : "PASSED");
}
//------------------------------------------------------------------------------------------ route switching on the deepest classes
static void scan() {
  loadOrBuild(MET, false, false);  // T1 (and TW) of OBTM
  vector<u64> C, W;
  CHECK(readLayers(DIR + "/layers.txt", C, W), "layers.txt");
  vector<u64> deep;
  for (int d = 12; d < (int)C.size(); d++) {
    vector<u64> L = loadLayer(d);
    CHECK(L.size() == C[d], "layer %d list has %zu entries, expected %llu", d, L.size(), (unsigned long long)C[d]);
    deep.insert(deep.end(), L.begin(), L.end());
  }
  sort(deep.begin(), deep.end());
  auto isDeep = [&](u32 a, u32 a1, u32 b, int p) { return binary_search(deep.begin(), deep.end(), canonIdx(a, a1, b, p)); };
  // route for one special pair P (with split sp), second pair Q: stage 1 (T1 <= 7) and then the 43-move stage 2 (at most 11), or the
  // route of the paper (stage 1' distance <= 11, then 7 by B_7 = empty for even parity)
  auto routeOK = [&](u32 P, u32 sp, u32 Q, int p) { return T1[idx1(P, sp)] <= 7 || !isDeep(P, sp, Q, p); };
  long n = 0, byA = 0, byB = 0, byC = 0, unc = 0;
  u64 rawUnc = 0, rawAll = 0;
  vector<u64> U;
  for (int d = 12; d < (int)C.size(); d++) {
    for (u64 gi : loadLayer(d)) {
      u32 a, a1, b;
      int p;
      decode(gi, a, a1, b, p);
      u32 c = ALL ^ a ^ b;
      n++;
      rawAll += weightOf(gi);
      if (T1[idx1(a, a1)] <= 7) { byA++; continue; }
      auto all70 = [&](u32 P, u32 Q) {
        for (u32 k = 0; k < 70; k++)
          if (!routeOK(P, pdep24(U4of8[k], P), Q, p)) return false;
        return true;
      };
      if (all70(b, a)) { byB++; continue; }
      if (all70(c, a)) { byC++; continue; }
      unc++;
      rawUnc += weightOf(gi);
      U.push_back(gi);
    }
  }
  printf("classes at depth >= 12: %ld (raw %llu); covered by pair A (T1 <= 7): %ld, by pair B for all 70 splits: %ld, by pair C: %ld; "
         "UNCOVERED %ld (raw %llu)\n", n, (unsigned long long)rawAll, byA, byB, byC, unc, (unsigned long long)rawUnc);
  FILE* f = fopen((DIR + "/uncovered.txt").c_str(), "w");
  CHECK(f, "uncovered.txt");
  for (u64 gi : U) {
    u32 a, a1, b;
    int p;
    decode(gi, a, a1, b, p);
    fprintf(f, "%llu %06x %06x %06x %d %u\n", (unsigned long long)gi, a, a1, b, p, weightOf(gi));
  }
  fclose(f);
  printf("wrote %s/uncovered.txt (index a a1 b par orbit)\n", DIR.c_str());
}
int main(int ac, char** av) {
  CHECK(ac >= 2, "usage: stage1p_table unittest | rawcheck K | build | verify N [deepN] | scan");
  if (const char* e = getenv("M12_THREADS")) NT = atoi(e);
  setvbuf(stdout, 0, _IOLBF, 0);
  startWatchdog();
  string mode = av[1];
  setup();
  printf("stage1p_table %s: OBTM, %d threads, memory cap %.2f GB, data %s\n", mode.c_str(), NT, MEMCAP / 1e9, DIR.c_str());
  if (mode == "unittest") {
    unitTest();
    u64 nc, raw;
    countCanonical(nc, raw);
  } else if (mode == "rawcheck") rawCheck(ac > 2 ? atoi(av[2]) : 3);
  else if (mode == "build") build();
  else if (mode == "verify") verify(ac > 2 ? atol(av[2]) : 10000, ac > 3 ? atol(av[3]) : 200);
  else if (mode == "scan") scan();
  else die("unknown mode %s", mode.c_str());
  printf("done (%.0fs, peak footprint now %.2f GB)\n", el(), footprint() / 1e9);
}
