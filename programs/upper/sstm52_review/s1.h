// s1.h -- stage 1' distances as exact bit sets.  A slot is (row, column, parity, split):
//   row    = class of the 8-set a (spots of the special pair P) under the 48 cube symmetries, kept as one representative (15582 rows);
//   column = unordered split {b, c} of the other 16 spots into the two other pairs (6435);   parity = sign of the wing permutation;
//   split  = unordered split of a into P's two colours (35), stored as one 35-bit word.
// The goal sets used here are closed under the 48 symmetries, exchange of b and c, and exchange of P's colours, so a slot stands for its
// whole class; a class with symmetries of its own occupies several slots, which always agree.  raw states = sum of |orbit of a| * 4 * set bits.
// V(t+1) = V(t) + everything one unit move away (all 36 layer turns).  Goal sets may be added at later steps, so that
//   slot in V(T)  <=>  for some goal set G added at step s:  distance to G <= T - s.
#pragma once
#include "columns.h"
#include <sys/mman.h>
static const int NCOL = 6435;
static const u64 FULL35 = (1ull << 35) - 1;
static const size_t ROWB = 56320;  // 12870 words of 35 bits = 56307 bytes, rounded up (leaves room for 8-byte loads)
static SetRank<8>* RA;
static vector<u16> rowOf;   // by rank of a
static vector<u8> toRep;    // symmetry that takes a to the representative of its row
static vector<u32> repA;    // representative 8-set of a row
static vector<u8> orbA;     // number of 8-sets in the row
static u8 SPL[256];         // 4-subset of 8 -> unordered split 0..34
static u8 splMask[35];
static u16 COL[65536];      // 8-subset of 16 -> unordered split 0..6434
static u16 colMask[NCOL];
static int NR;
static void buildS1() {
  RA = new SetRank<8>;
  const size_t n = RA->set.size();
  NEED(n == 735471, "8-subsets of 24");
  rowOf.assign(n, 0xffff), toRep.assign(n, 0);
  for (size_t i = 0; i < n; i++) if (rowOf[i] == 0xffff) {
    const u32 a = RA->set[i];
    int sz = 0;
    for (int g = 0; g < 48; g++) { u32 j = (*RA)(GC[g](a)); if (rowOf[j] == 0xffff) rowOf[j] = repA.size(), toRep[j] = GINV[g], sz++; }
    repA.push_back(a), orbA.push_back(sz);
  }
  NR = repA.size();
  int k = 0;
  for (int v = 0; v < 256; v++) SPL[v] = 0xff;
  for (int v = 0; v < 256; v++) if (__builtin_popcount(v) == 4 && (v & 1)) splMask[k] = v, SPL[v] = SPL[v ^ 255] = k++;
  NEED(k == 35, "splits of 8");
  k = 0;
  for (int v = 0; v < 65536; v++) COL[v] = 0xffff;
  for (int v = 0; v < 65536; v++) if (__builtin_popcount(v) == 8 && (v & 1)) colMask[k] = v, COL[v] = COL[v ^ 65535] = k++;
  NEED(k == NCOL, "splits of 16");
  u64 raw = 0;
  for (int r = 0; r < NR; r++) raw += orbA[r];
  NEED(raw == n, "rows");
}
struct Table {
  u8* d;
  size_t bytes;
  Table() : bytes((size_t)NR * ROWB + 64) { d = (u8*)mmap(0, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0); NEED(d != MAP_FAILED, "mmap"); }
  ~Table() { munmap(d, bytes); }
  Table(const Table&) = delete;
  inline u64 word(int row, int col, int p) const { const u64 b = 35ull * (2 * col + p); u64 v; memcpy(&v, d + row * ROWB + (b >> 3), 8); return v >> (b & 7) & FULL35; }
  void setBit(int row, int col, int p, int s) { const u64 b = 35ull * (2 * col + p) + s; d[row * ROWB + (b >> 3)] |= 1 << (b & 7); }
};
static inline u64 word35(const u8* row, int k) { const u64 b = 35ull * k; u64 v; memcpy(&v, row + (b >> 3), 8); return v >> (b & 7) & FULL35; }
static void packRow(const u64* w, u8* out) {
  unsigned __int128 acc = 0;
  int n = 0;
  size_t o = 0;
  for (int k = 0; k < 2 * NCOL; k++) {
    acc |= (unsigned __int128)w[k] << n, n += 35;
    while (n >= 32) { u32 v = (u32)acc; memcpy(out + o, &v, 4); o += 4, acc >>= 32, n -= 32; }
  }
  while (n > 0) { out[o++] = (u8)acc; acc >>= 8, n -= 8; }
}
// position of a state (a, a1, b, p), any raw masks with a1 in a, b outside a
struct Slot { int row, col, p, s; };
static inline Slot slotOf(u32 a, u32 a1, u32 b, int p) {
  const u32 id = (*RA)(a);
  const int r = rowOf[id];
  const Im& g = GC[toRep[id]];
  const u32 A = repA[r];
  return {r, COL[squeeze(g(b), ALL24 ^ A)], p, SPL[squeeze(g(a1), A)]};
}
static inline bool isIn(const Table& V, u32 a, u32 a1, u32 b, int p) { Slot x = slotOf(a, a1, b, p); return V.word(x.row, x.col, x.p) >> x.s & 1; }
static inline u64 wordFor(const Table& V, u32 a, u32 b, int p) {  // is every colouring of a in V?  (only fullness of the word is used)
  const u32 id = (*RA)(a);
  const int r = rowOf[id];
  return V.word(r, COL[squeeze(GC[toRep[id]](b), ALL24 ^ repA[r])], p);
}

// Pull step: W = V + { x : u x in V for some unit move u }.  Returns nothing; rows are independent.
static void dilate(const Table& V, Table& W) {
  inParallel(NR, 8, [&](size_t r, int) {
    static thread_local vector<u64> acc(2 * NCOL);
    const u8* own = V.d + r * ROWB;
    bool allFull = true;
    for (int k = 0; k < 2 * NCOL; k++) acc[k] = word35(own, k), allFull &= acc[k] == FULL35;
    if (!allFull) {
      const u32 a = repA[r];
      u8 pa[8], pb[16];
      for (int i = 0, x = 0, y = 0; i < 24; i++) if (a >> i & 1) pa[x++] = i; else pb[y++] = i;
      for (int u = 0; u < 36; u++) {
        const u32 id = (*RA)(UC[u](a));
        const int r2 = rowOf[id];
        const Rig& g = RG[toRep[id]];
        const u32 A2 = repA[r2];
        u8 posn[24];
        for (int i = 0, x = 0, y = 0; i < 24; i++) posn[i] = A2 >> i & 1 ? x++ : y++;
        u8 m8[8], m16[16];
        for (int j = 0; j < 8; j++) m8[j] = posn[g.c[TU[u].c[pa[j]]]];
        for (int j = 0; j < 16; j++) m16[j] = posn[g.c[TU[u].c[pb[j]]]];
        u64 T[5][128];
        memset(T, 0, sizeof T);
        for (int s = 0; s < 35; s++) {
          int v = 0;
          for (int j = 0; j < 8; j++) if (splMask[s] >> j & 1) v |= 1 << m8[j];
          const int j2 = SPL[v];  // slot s here corresponds to split j2 there
          T[j2 / 7][1 << j2 % 7] = 1ull << s;
        }
        for (int c = 0; c < 5; c++) for (int v = 1; v < 128; v++) if (v & (v - 1)) T[c][v] = T[c][v & (v - 1)] | T[c][v & -v];
        u16 lo[256], hi[256];
        lo[0] = hi[0] = 0;
        for (int j = 0; j < 8; j++) for (int v = 0; v < 1 << j; v++) lo[v | 1 << j] = lo[v] | 1 << m16[j], hi[v | 1 << j] = hi[v] | 1 << m16[8 + j];
        const u8* src = V.d + (size_t)r2 * ROWB;
        const int od = TU[u].wodd;
        for (int c = 0; c < NCOL; c++) {
          const int c2 = COL[lo[colMask[c] & 255] | hi[colMask[c] >> 8]];
          for (int p = 0; p < 2; p++) {
            const u64 w = word35(src, 2 * c2 + (p ^ od));
            acc[2 * c + p] |= T[0][w & 127] | T[1][w >> 7 & 127] | T[2][w >> 14 & 127] | T[3][w >> 21 & 127] | T[4][w >> 28];
          }
        }
      }
    }
    packRow(acc.data(), W.d + r * ROWB);
  });
}
static u64 rawCount(const Table& V, u64* slots = nullptr) {
  vector<u64> n(threadsWanted(), 0), m(threadsWanted(), 0);
  inParallel(NR, 64, [&](size_t r, int t) { u64 c = 0; const u64* w = (const u64*)(V.d + r * ROWB); for (size_t j = 0; j < ROWB / 8; j++) c += __builtin_popcountll(w[j]); n[t] += c * orbA[r] * 4, m[t] += c; });
  u64 s = 0, k = 0;
  for (size_t t = 0; t < n.size(); t++) s += n[t], k += m[t];
  if (slots) *slots = k;
  return s;
}

//------------------------------------------------------------------------------------------------ goal sets (P on an axis)
// On an axis the state is a stage 2 start column: turn the axis to z, C = b (or c), F = a1.
static bool diagonalAndSide(u32 F) {  // one z face carries two diagonal spots, the other two neighbouring spots (16 patterns)
  int d = 0, s = 0;
  for (int f = 4; f < 6; f++) {
    u32 m = F & FACES[f];
    if (__builtin_popcount(m) != 2) return false;
    int i = __builtin_ctz(m), j = 31 - __builtin_clz(m), diff = 0;
    for (int k = 0; k < 2; k++) diff += CENP[i].c[k] != CENP[j].c[k];
    if (diff == 2) d++; else s++;
  }
  return d == 1 && s == 1;
}
enum { G_P12 = 0, G_ZETA = 1, G_ZG = 2 };
static vector<u8> Z10col;  // raw columns in the (claimed or proved) set Z10
static bool inGoal(int kind, u32 q) {
  const int jf = q / 2 % NF, ic = q / 2 / NF, p = q & 1;
  const bool axes = cMask(ic) == AXS[0] || cMask(ic) == AXS[1];
  if (kind == G_P12) return p == 0 && axes && contains(PAT12, fMask(jf));
  if (kind == G_ZETA) return !(p == 1 && axes && diagonalAndSide(fMask(jf)));
  return Z10col[q];
}
static int zTurn[3];  // a rotation that takes axis a to z
static void buildTurns() { for (int a = 0; a < 3; a++) { zTurn[a] = -1; for (int g = 0; g < 48; g++) if (RG[g].det == 1 && GC[g](AXS[a]) == AXS[2] && zTurn[a] < 0) zTurn[a] = g; NEED(zTurn[a] >= 0, "turn"); } }
// column of a state whose pair P lies on an axis
static u32 columnOf(u32 a, u32 a1, u32 b, int p) { const int ax = axisOfMask(a); NEED(ax >= 0, "pair is not on an axis"); const Im& g = GC[zTurn[ax]]; return qOf(g(b), g(a1), p); }
static u64 addGoals(Table& V, int kind) {  // returns the number of raw goal states
  const u32 id = (*RA)(AXS[2]);
  const int r = rowOf[id];
  const u32 A = repA[r];
  NEED(axisOfMask(A) >= 0, "axis row");
  NEED(orbA[r] == 3, "axis row has 3 members");
  u64 n = 0;
  for (int c = 0; c < NCOL; c++) for (int s = 0; s < 35; s++) for (int p = 0; p < 2; p++) if (inGoal(kind, columnOf(A, spread(splMask[s], A), spread(colMask[c], ALL24 ^ A), p))) V.setBit(r, c, p, s), n += 12;
  return n;
}
static void loadZ10(const char* path) {  // list of class numbers (first number of each line)
  Z10col.assign(NQ, 0);
  vector<u8> in(CLS.size(), 0);
  FILE* f = fopen(path, "r");
  NEED(f, "cannot read %s", path);
  int k;
  while (fscanf(f, "%d%*[^\n]", &k) == 1) NEED(k >= 0 && k < (int)CLS.size(), "class number"), in[k] = 1;
  fclose(f);
  for (u32 q = 0; q < (u32)NQ; q++) Z10col[q] = in[QCLS[q]];
}
