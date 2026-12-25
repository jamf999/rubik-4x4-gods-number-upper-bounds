// st1.h -- stage 1' : how many moves bring a colour pair P to a goal set, for ALL centre colourings.  Exact layers as bit tables.
//
// State (a, a1, b, p): a = the 8 spots of P, a1 = the 4 of them with P's first colour, b = the 8 spots of a second pair, p = wing parity.
// 735,471 x 70 x 12,870 x 2 = 1,325,171,647,800 raw states.  All goal sets used are unions of start-column classes, so they are closed under the 48 cube
// symmetries, under exchanging P's two colours (a1 <-> a - a1) and under exchanging the two other pairs (b <-> c); membership is stored for
//     row  = orbit of a under the 48 symmetries, represented by its least mask (15,582 rows),
//     cell = 2 * (unordered split {b,c} of the other 16 spots, 6,435 of them) + p,
//     bit  = unordered split {a1, a-a1} (35 of them); a cell takes 5 bytes.
// A row is 64,350 bytes, a table 1.003 GB.  Each stored bit stands for 4 x (size of the orbit of a) raw states (a class with symmetries of its own has
// several stored bits; they are equal, and the raw count is still right).
//
// One step (all 36 unit moves):  W = V + { x : some u x is in V }.  Rows of W are computed independently from V.  A goal set may be added after some steps:
//     after T steps a state is in the table  <=>  for some goal set G added after s steps its distance to G is at most T - s.
#pragma once
#include "cols.h"

static const int NSP = 6435, NCELL = 2 * NSP;
static const size_t ROWBYTES = 5 * (size_t)NCELL;
static const u64 ALL35 = (1ull << 35) - 1;
static vector<u32> set8;            // the 735,471 8-sets, increasing
static vector<u32> hiBase;          // rank of an 8-set = hiBase[top 12 bits] + loRank[low 12 bits]
static vector<u16> loRank;
static inline u32 rank8(u32 m) { return hiBase[m >> 12] + loRank[m & 4095]; }
static vector<u16> rowOfSet;        // rank -> row
static vector<u8> symToRep;         // rank -> a symmetry that carries the set to its representative
static vector<u32> repOf;           // row -> representative
static vector<u8> orbOf;            // row -> size of the orbit
static vector<vector<u8>> stabOf;   // row -> symmetries that keep the representative
static int NROW;
static u8 split35[256], mask35[35]; // 4-subset of 8 -> unordered split; the mask that holds bit 0
static u16 split64[65536], mask64[NSP];  // the same for 8-subsets of 16

static void buildSt1() {
  buildCols();
  int c[13] = {0};
  loRank.assign(4096, 0), hiBase.assign(4096, 0);
  for (int v = 0; v < 4096; v++) loRank[v] = c[__builtin_popcount(v)]++;
  u32 at = 0;
  for (int h = 0; h < 4096; h++) { const int k = 8 - __builtin_popcount(h); hiBase[h] = at; if (k >= 0) at += c[k]; }
  for (u32 m = 0; m < 1u << 24; m++) if (__builtin_popcount(m) == 8) { REQ(rank8(m) == set8.size(), "rank"); set8.push_back(m); }
  REQ(set8.size() == 735471, "8-sets");
  rowOfSet.assign(set8.size(), 0xffff), symToRep.assign(set8.size(), 0);
  u64 sum = 0;
  for (size_t i = 0; i < set8.size(); i++) if (rowOfSet[i] == 0xffff) {
    const u32 a = set8[i];
    int size = 0;
    vector<u8> st;
    for (int g = 0; g < 48; g++) {
      const u32 b = SX[g](a), r = rank8(b);
      if (b == a) st.push_back(g);
      if (rowOfSet[r] == 0xffff) rowOfSet[r] = repOf.size(), symToRep[r] = symInv[g], size++;
    }
    REQ(size * (int)st.size() == 48, "orbit times stabiliser");
    repOf.push_back(a), orbOf.push_back(size), stabOf.push_back(st), sum += size;
  }
  NROW = repOf.size();
  REQ(sum == set8.size(), "orbits");
  for (size_t i = 0; i < set8.size(); i++) REQ(SX[symToRep[i]](set8[i]) == repOf[rowOfSet[i]], "symmetry to the representative");
  int n = 0;
  for (int v = 1; v < 256; v += 2) if (__builtin_popcount(v) == 4) split35[v] = split35[255 ^ v] = n, mask35[n++] = v;
  REQ(n == 35, "splits of 8");
  n = 0;
  for (int v = 1; v < 65536; v += 2) if (__builtin_popcount(v) == 8) split64[v] = split64[65535 ^ v] = n, mask64[n++] = v;
  REQ(n == NSP, "splits of 16");
}
struct Tab {
  u8* d;
  size_t len;
  Tab() : len((size_t)NROW * ROWBYTES + 16) { d = (u8*)mmap(nullptr, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0); REQ(d != MAP_FAILED, "mmap"); }
  ~Tab() { munmap(d, len); }
  Tab(const Tab&) = delete;
  u8* row(int r) const { return d + (size_t)r * ROWBYTES; }
};
static inline u64 cell(const u8* row, int k) { u64 v; memcpy(&v, row + 5 * (size_t)k, 8); return v & ALL35; }  // reads 3 bytes too many: Tab has 16 spare bytes
static inline void setCell(u8* row, int k, u64 v) { memcpy(row + 5 * (size_t)k, &v, 5); }
struct Addr { int row, k, bit; };
static inline Addr addrOf(u32 a, u32 a1, u32 b, int p) {
  const u32 r = rank8(a);
  const int w = rowOfSet[r];
  const SetMap& g = SX[symToRep[r]];
  const u32 A = repOf[w];
  return {w, 2 * split64[gather(g(b), FULL24 ^ A)] + p, split35[gather(g(a1), A)]};
}
static inline bool inTab(const Tab& V, u32 a, u32 a1, u32 b, int p) { const Addr x = addrOf(a, a1, b, p); return cell(V.row(x.row), x.k) >> x.bit & 1; }
// the 35 colourings of P for given spots; bits in the order of the representative (use only: how many, or are all set)
static inline u64 colourings(const Tab& V, u32 a, u32 b, int p) {
  const u32 r = rank8(a);
  const int w = rowOfSet[r];
  return cell(V.row(w), 2 * split64[gather(SX[symToRep[r]](b), FULL24 ^ repOf[w])] + p);
}
static void step(const Tab& V, Tab& W) {
  parallel(NROW, 4, [&](size_t r, int) {
    const u8* own = V.row(r);
    u8* out = W.row(r);
    static thread_local vector<u64> acc;
    acc.resize(NCELL);
    u64 all = ALL35;
    for (int k = 0; k < NCELL; k++) acc[k] = cell(own, k), all &= acc[k];
    if (all == ALL35) { memcpy(out, own, ROWBYTES); return; }
    const u32 A = repOf[r];
    int pa[8], pb[16];
    for (int i = 0, x = 0, y = 0; i < 24; i++) if (A >> i & 1) pa[x++] = i; else pb[y++] = i;
    for (int u = 0; u < 36; u++) {
      const u32 id = rank8(MX[u](A));
      const int r2 = rowOfSet[id], g = symToRep[id];
      const u32 A2 = repOf[r2];
      int pos[24];
      for (int i = 0, x = 0, y = 0; i < 24; i++) pos[i] = A2 >> i & 1 ? x++ : y++;
      int m8[8], m16[16];
      for (int i = 0; i < 8; i++) m8[i] = pos[SG[g].x[MV[u].x[pa[i]]]];
      for (int i = 0; i < 16; i++) m16[i] = pos[SG[g].x[MV[u].x[pb[i]]]];
      // colourings: bit s here is bit s' there; five tables of 7 bits turn a word of row r2 into a word of row r
      u64 tb[5][128];
      memset(tb, 0, sizeof tb);
      for (int s = 0; s < 35; s++) {
        int v = 0;
        for (int i = 0; i < 8; i++) if (mask35[s] >> i & 1) v |= 1 << m8[i];
        tb[split35[v] / 7][1 << split35[v] % 7] = 1ull << s;
      }
      for (auto& t : tb) for (int v = 3; v < 128; v++) if (v & (v - 1)) t[v] = t[v & (v - 1)] | t[v & -v];
      u16 lo[256], hi[256];
      lo[0] = hi[0] = 0;
      for (int i = 0; i < 8; i++) for (int v = 0; v < 1 << i; v++) lo[v | 1 << i] = lo[v] | 1 << m16[i], hi[v | 1 << i] = hi[v] | 1 << m16[8 + i];
      const u8* src = V.row(r2);
      const int od = MV[u].wodd;
      for (int c = 0; c < NSP; c++) {
        const int c2 = split64[(u16)(lo[mask64[c] & 255] | hi[mask64[c] >> 8])];
        for (int p = 0; p < 2; p++) { const u64 w = cell(src, 2 * c2 + (p ^ od)); acc[2 * c + p] |= tb[0][w & 127] | tb[1][w >> 7 & 127] | tb[2][w >> 14 & 127] | tb[3][w >> 21 & 127] | tb[4][w >> 28]; }
      }
    }
    for (int k = 0; k < NCELL; k++) setCell(out, k, acc[k]);
  });
}
static u64 rawIn(const Tab& V) {
  std::atomic<u64> s(0);
  parallel(NROW, 32, [&](size_t r, int) { u64 n = 0; const u8* w = V.row(r); for (int k = 0; k < NCELL; k++) n += __builtin_popcountll(cell(w, k)); s += n * orbOf[r] * 4; });
  return s;
}
static const u64 RAWALL = 735471ull * 70 * 12870 * 2;

// ---------------------------------------------------------------------------------------------- goal sets
// P on an axis: turn that axis to z; then C = b, F = a1 is a start column of stage 2 (cols.h).
static u32 columnOf(u32 a, u32 a1, u32 b, int p) { const int x = axisOf(a); REQ(x >= 0, "P is not on an axis"); const SetMap& g = SX[toZ[x]]; return colOfMasks(g(b), g(a1), p); }
static bool badZeta(u32 q) {  // the one class that the 43-move stage 2 does not finish within 11: p odd, other pairs on their axes, one z face with two
  if (!(q & 1) || (colC(q) != 0x00ffu && colC(q) != 0xff00u)) return false;  //   diagonal spots of a colour, the other z face with two neighbouring spots
  int dia = 0, nei = 0;
  for (int f = 0; f < 2; f++) {
    const u32 v = colF(q) >> (16 + 4 * f) & 15;  // the spots of one face are numbered 2i+j
    if (v == 6 || v == 9) dia++;
    else if (v == 3 || v == 5 || v == 10 || v == 12) nei++;
  }
  return dia == 1 && nei == 1;
}
struct Goals { vector<u8> col; };  // which raw columns are goals
static Goals goalsP12() { Goals g; g.col.assign(NCOL, 0); for (u32 q = 0; q < NCOL; q++) g.col[q] = goalCol(q); return g; }
static Goals goalsZeta() { Goals g; g.col.assign(NCOL, 0); for (u32 q = 0; q < NCOL; q++) g.col[q] = !badZeta(q); return g; }
static Goals goalsList(const char* path) {  // classes of a file, first number of each line
  Goals g;
  g.col.assign(NCOL, 0);
  vector<u8> in(CC.size(), 0);
  FILE* f = fopen(path, "r");
  REQ(f, "cannot open %s", path);
  char l[1024];
  size_t n = 0;
  while (fgets(l, sizeof l, f)) { const int k = atoi(l); REQ(k >= 0 && k < (int)CC.size() && !in[k], "class %d", k); in[k] = 1, n++; }
  fclose(f);
  for (u32 q = 0; q < NCOL; q++) g.col[q] = in[classOfCol[q]];
  printf("goal columns from %s: %zu classes\n", path, n);
  return g;
}
static u64 addGoals(Tab& V, const Goals& g) {  // returns the raw number of goal states of g
  const int r = rowOfSet[rank8(axisMask(0))];
  const u32 A = repOf[r];
  REQ(axisOf(A) >= 0 && orbOf[r] == 3, "the axis row");
  for (u32 q = 0; q < NCOL; q++) REQ(g.col[q] == g.col[CC[classOfCol[q]].rep], "a goal set cuts a class: it is not closed under the symmetries");
  u64 n = 0;
  for (int c = 0; c < NSP; c++) for (int p = 0; p < 2; p++) {
    u64 w = cell(V.row(r), 2 * c + p);
    for (int s = 0; s < 35; s++) if (g.col[columnOf(A, scatter(mask35[s], A), scatter(mask64[c], FULL24 ^ A), p)]) w |= 1ull << s, n += 12;
    setCell(V.row(r), 2 * c + p, w);
  }
  return n;
}
