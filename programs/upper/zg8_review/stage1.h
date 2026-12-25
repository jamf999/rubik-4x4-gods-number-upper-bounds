// stage1.h -- stage 1' for a fixed colour pair A: state (a, a1, b, p) under the 63 block turns, goal = pair A on an axis with a good stage 2 column there.
//
//   a  = the 8 centre spots of pair A,  a1 = the 4 of its first colour,  b = the 8 spots of pair B,  p = sign of the wing permutation.
//   Raw states: C(24,8) x 70 x 12,870 x 2 = 1,325,171,647,800.
// GOAL.  For an axis X let g be a cube symmetry taking X to the F/B axis.  (a, a1, b, p) is a goal iff for some X: g(a) = the 8 F/B spots and the column
//   (C, F, p) = (g(b), g(a1), p) is in the good list.  Symmetries are even on the wing places, so p is the same before and after.  The choice of g does not matter
//   because the list is closed under the 16 symmetries of the F/B axis (checked when it is read).
// TABLE.  Rows: a up to the 48 symmetries (15,582 of them).  In a row: the 35 ways to split a into two fours, the 6,435 ways to split the other 16 spots into two
//   eights, p.  The list is closed under exchanging the two colours of A (complement of F) and pairs B and C (complement of C), so distances depend on the
//   unordered splits only.  One bit stands for |orbit of a| x 4 raw states.
//   Record of 9 bytes per (row, split of the 16): bits 0..34 = splits of a with p = 0, bits 35..69 with p = 1.
#pragma once
#include "stage2.h"
namespace zr {
static const int NS8 = 735471, NBC = 6435, NSP = 35;
static vector<u8> goodCol;           // per raw stage 2 column
static u32 binom[25][9];
static u32 rank8(u32 s) {  // 8-subsets of 24
  u32 r = 0;
  for (int i = 1; s; s &= s - 1, i++) r += binom[__builtin_ctz(s)][i];
  return r;
}
static vector<u32> set8;             // by rank
static vector<u32> rowRep;           // representative a of a row
static vector<int> rowSize;          // |orbit|
static vector<u16> rowOf;            // rank of a -> row
static vector<u8> rowSym;            // rank of a -> symmetry that takes a to the representative
static u16 bcRank[32768], bcMask[NBC];  // 8 of 16 with position 0 inside: index = mask >> 1
static u8 spRank[128], spMask[NSP];     // 4 of 8 with position 0 inside
static vector<int> toZ[3];           // symmetries taking the spots of axis X = 0, 1, 2 to the F/B spots
static const u32 AXIS[3] = {XS, YS, ZS};

static void buildStage1() {
  memset(binom, 0, sizeof binom);
  for (int n = 0; n <= 24; n++) {
    binom[n][0] = 1;
    for (int k = 1; k <= 8; k++) binom[n][k] = n ? binom[n - 1][k - 1] + binom[n - 1][k] : 0;
  }
  set8.assign(NS8, 0);
  u32 cnt = 0;
  for (u32 s = 0; s <= FULL; s++)
    if (__builtin_popcount(s) == 8) set8.at(rank8(s)) = s, cnt++;
  REQ(cnt == (u32)NS8, "8-sets");
  rowOf.assign(NS8, 0xffff), rowSym.assign(NS8, 0);
  for (u32 r = 0; r < (u32)NS8; r++) {
    if (rowOf[r] != 0xffff) continue;
    int sz = 0;
    const u32 a = set8[r];
    for (int g = 0; g < 48; g++) {
      const u32 q = rank8(SYC[g](a));
      if (rowOf[q] == 0xffff) rowOf[q] = rowRep.size(), rowSym[q] = SYINV[g], sz++;
      REQ(rowOf[q] == rowRep.size(), "row orbits overlap");
    }
    rowRep.push_back(a), rowSize.push_back(sz);
  }
  u64 all = 0;
  for (int s : rowSize) all += s;
  REQ(all == (u64)NS8, "rows do not cover the 8-sets");
  for (u32 r = 0; r < (u32)NS8; r++) REQ(SYC[rowSym[r]](set8[r]) == rowRep[rowOf[r]], "row symmetry");
  int n = 0;
  memset(bcRank, 0xff, sizeof bcRank), memset(spRank, 0xff, sizeof spRank);
  for (u32 v = 1; v < 65536; v += 2)
    if (__builtin_popcount(v) == 8) bcRank[v >> 1] = n, bcMask[n++] = v;
  REQ(n == NBC, "splits of 16");
  n = 0;
  for (u32 v = 1; v < 256; v += 2)
    if (__builtin_popcount(v) == 4) spRank[v >> 1] = n, spMask[n++] = v;
  REQ(n == NSP, "splits of 8");
  for (int g = 0; g < 48; g++)
    for (int X = 0; X < 3; X++)
      if (SYC[g](AXIS[X]) == ZS) toZ[X].push_back(g);
  for (auto& v : toZ) REQ(v.size() == 16, "symmetries to the z axis");
}
// the good list: classes (numbers of KL) -> raw columns
static void setGood(const vector<int>& classes) {
  vector<char> g(KL.size(), 0);
  for (int k : classes) g.at(k) = 1;
  goodCol.assign(NQ, 0);
  for (u32 q = 0; q < (u32)NQ; q++) goodCol[q] = g[klassOf[q]];
  for (u32 q = 0; q < (u32)NQ; q++) {  // closed under the 16 symmetries and the two complements
    const u32 C = qC(q), F = qF(q);
    REQ(goodCol[qOf(C ^ SIDE, F, q & 1)] == goodCol[q] && goodCol[qOf(C, F ^ ZS, q & 1)] == goodCol[q], "complements");
    for (int s : SYZ) REQ(goodCol[qOf(SYC[s](C), SYC[s](F), q & 1)] == goodCol[q], "symmetries");
  }
}
struct Raw1 {  // a raw state
  u32 a, a1, b;
  int p;
};
static Raw1 turn(const Raw1& s, int m) { return {MVC[m](s.a), MVC[m](s.a1), MVC[m](s.b), s.p ^ MV[m].odd}; }
static bool isGoal(const Raw1& s) {
  for (int X = 0; X < 3; X++)
    if (s.a == AXIS[X]) {
      const SetMap& g = SYC[toZ[X][0]];
      return goodCol[qOf(g(s.b), g(s.a1), s.p)];
    }
  return false;
}
// positions: the spots of a set in increasing order
static inline u32 packBits(u32 s, u32 set) {  // the members of s inside set, as a mask of positions
  u32 r = 0;
  for (int i = 0; set; set &= set - 1, i++)
    if (s >> __builtin_ctz(set) & 1) r |= 1u << i;
  return r;
}
static inline u32 spreadBits(u32 v, u32 set) {
  u32 r = 0;
  for (int i = 0; set; set &= set - 1, i++)
    if (v >> i & 1) r |= set & -set;
  return r;
}
struct Slot {
  u32 row;
  int bc, sp, p;
};
static Slot slotOf(const Raw1& s) {
  const u32 r = rank8(s.a), row = rowOf[r], rep = rowRep[row];
  const SetMap& g = SYC[rowSym[r]];
  u32 v = packBits(g(s.b), FULL ^ rep), w = packBits(g(s.a1), rep);
  if (!(v & 1)) v ^= 0xffff;
  if (!(w & 1)) w ^= 0xff;
  return {row, bcRank[v >> 1], spRank[w >> 1], s.p};
}
static Raw1 rawOf(const Slot& t) { return {rowRep[t.row], spreadBits(spMask[t.sp], rowRep[t.row]), spreadBits(bcMask[t.bc], FULL ^ rowRep[t.row]), t.p}; }

static const u64 M35 = (1ull << 35) - 1;
struct Table {  // 9 bytes per (row, split of the 16)
  vector<u8> b;
  void init() { b.assign(rowRep.size() * NBC * 9 + 8, 0); }
  static size_t at(u32 row, int bc) { return ((size_t)row * NBC + bc) * 9; }
  void get(u32 row, int bc, u64& p0, u64& p1) const {
    u64 v;
    const u8* q = &b[at(row, bc)];
    memcpy(&v, q, 8);
    p0 = v & M35, p1 = v >> 35 | (u64)(q[8] & 0x3f) << 29;
  }
  void set(u32 row, int bc, u64 p0, u64 p1) {
    const u64 v = p0 | p1 << 35;
    u8* q = &b[at(row, bc)];
    memcpy(q, &v, 8);
    q[8] = p1 >> 29;
  }
  bool has(const Slot& s) const {
    u64 p[2];
    get(s.row, s.bc, p[0], p[1]);
    return p[s.p] >> s.sp & 1;
  }
};
}  // namespace zr
