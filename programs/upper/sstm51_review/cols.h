// cols.h -- stage 2 seen from its start columns.
// The special pair P is on the z axis.  A stage 2 state is (S, q): S = the 12 places called low, column q = (C, F, p) with
//   C = the 8 of the 16 spots on the x and y faces that carry one fixed other pair,  F = the 4 of the 8 z spots that carry one fixed colour of P,
//   p = wing parity.   12,870 x 70 x 2 = 1,801,800 columns.
// Moves: the 28 unit moves that keep the z spots.  Goals (48): S = LOW or HIGH, C = the x faces or the y faces, F one of the 12 patterns, p = 0.
// R_D(q) = { S : (S,q) is within D moves of a goal }.  R_D is computed directly from the definition:
//   ball5 = all states within 5 moves of a goal (breadth-first search over raw states, no symmetry), listed by column;
//   R_D(q) = union over all words w of at most D-5 moves of w^-1 ( ball5 at column w(q) ).
// Turns about one axis commute, so only words whose consecutive turns about one axis have increasing layer numbers are used; every product of at
// most L unit moves is the value of such a word of at most L moves.
#pragma once
#include "pairs.h"

static const int NCS = 12870, NFS = 70;
static const u32 NCOL = 2u * NCS * NFS;
static vector<u16> cOf, fOf;            // index -> mask (C as 16 bits, F as 8 bits)
static vector<u16> cRank, fRank;        // mask -> index
static vector<int> M28;                 // the 28 unit moves of stage 2
static vector<int> SYMZ;                // the 16 symmetries that keep the z axis
static vector<vector<u16>> mvC, mvF;    // [k][index]: action of the k-th stage 2 move
static inline u32 colId(int c, int f, int p) { return ((u32)c * NFS + f) * 2 + p; }
static inline u32 colC(u32 q) { return cOf[q / (2 * NFS)]; }
static inline u32 colF(u32 q) { return (u32)fOf[q / 2 % NFS] << 16; }
static inline u32 colOfMasks(u32 C, u32 F, int p) { return colId(cRank[C & 0xffff], fRank[F >> 16], p); }
static bool goalCol(u32 q) { return !(q & 1) && (colC(q) == 0x00ffu || colC(q) == 0xff00u) && inVec(P12z, colF(q)); }

struct ColClass { u32 rep; int size; };
static vector<ColClass> CC;             // classes under the 16 symmetries and the complements of C and of F
static vector<u16> classOfCol;
static void buildCols() {
  buildGeo();
  cRank.assign(65536, 0xffff), fRank.assign(256, 0xffff);
  for (int v = 0; v < 65536; v++) if (__builtin_popcount(v) == 8) cRank[v] = cOf.size(), cOf.push_back(v);
  for (int v = 0; v < 256; v++) if (__builtin_popcount(v) == 4) fRank[v] = fOf.size(), fOf.push_back(v);
  REQ(cOf.size() == (size_t)NCS && fOf.size() == (size_t)NFS, "subset counts");
  for (int u = 0; u < 36; u++) if (MX[u](axisMask(2)) == axisMask(2)) {
    M28.push_back(u);
    vector<u16> a(NCS), b(NFS);
    for (int c = 0; c < NCS; c++) a[c] = cRank[MX[u](cOf[c])];
    for (int f = 0; f < NFS; f++) b[f] = fRank[MX[u]((u32)fOf[f] << 16) >> 16];
    mvC.push_back(a), mvF.push_back(b);
  }
  REQ(M28.size() == 28, "28 moves");
  for (int g = 0; g < 48; g++) if (SX[g](axisMask(2)) == axisMask(2)) SYMZ.push_back(g);
  REQ(SYMZ.size() == 16, "16 symmetries");
  classOfCol.assign(NCOL, 0xffff);
  u64 sum = 0;
  for (u32 q = 0; q < NCOL; q++) if (classOfCol[q] == 0xffff) {
    std::set<u32> orb;
    for (int g : SYMZ) for (int e = 0; e < 4; e++) {
      u32 C = SX[g](colC(q)), F = SX[g](colF(q));
      if (e & 1) C ^= 0xffffu;
      if (e & 2) F ^= 0xff0000u;
      orb.insert(colOfMasks(C, F, q & 1));
    }
    for (u32 r : orb) REQ(classOfCol[r] == 0xffff, "classes overlap"), classOfCol[r] = CC.size();
    REQ(*orb.begin() == q, "representative = least column");
    CC.push_back({q, (int)orb.size()}), sum += orb.size();
  }
  REQ(sum == NCOL && CC.size() < 0xffff, "classes do not add up");
}

// ball5: states within 5 moves of a goal, as lists of sets per column
static vector<u32> b5at, b5set;
static u64 ballLayer[6];
static void buildBall5() {
  vector<u64> prev, cur, all;           // key = column << 24 | S
  for (u32 q = 0; q < NCOL; q++) if (goalCol(q)) cur.push_back((u64)q << 24 | LOW), cur.push_back((u64)q << 24 | HIGH);
  std::sort(cur.begin(), cur.end());
  REQ(cur.size() == 48, "48 goals");
  ballLayer[0] = 48, all = cur;
  for (int d = 1; d <= 5; d++) {
    vector<u64> nx(cur.size() * 28);
    parallel(28, 1, [&](size_t k, int) {
      const int u = M28[k];
      for (size_t i = 0; i < cur.size(); i++) {
        const u32 q = cur[i] >> 24, S = cur[i] & FULL24;
        nx[i * 28 + k] = (u64)colId(mvC[k][q / (2 * NFS)], mvF[k][q / 2 % NFS], (q & 1) ^ MV[u].wodd) << 24 | MW[u](S);
      }
    });
    std::sort(nx.begin(), nx.end());
    nx.erase(std::unique(nx.begin(), nx.end()), nx.end());
    vector<u64> fresh;
    std::set_difference(nx.begin(), nx.end(), all.begin(), all.end(), std::back_inserter(fresh));
    vector<u64> m(all.size() + fresh.size());
    std::merge(all.begin(), all.end(), fresh.begin(), fresh.end(), m.begin());
    all.swap(m), cur.swap(fresh);
    ballLayer[d] = cur.size();
  }
  b5at.assign(NCOL + 1, 0), b5set.resize(all.size());
  for (size_t i = 0; i < all.size(); i++) b5at[(all[i] >> 24) + 1]++, b5set[i] = all[i] & FULL24;
  for (u32 q = 0; q < NCOL; q++) b5at[q + 1] += b5at[q];
}
struct Puller {  // collects R_D(q); one object per thread
  SetBits* R = nullptr;
  int L = 0, path[8];
  u64 words = 0;
  void rec(int c, int f, int p, int depth, int lastAx, int lastLay) {
    words++;
    const u32 q = colId(c, f, p);
    for (u32 i = b5at[q], e = b5at[q + 1]; i < e; i++) { u32 S = b5set[i]; for (int k = depth - 1; k >= 0; k--) S = MWinv[path[k]](S); sbPut(*R, S); }
    if (depth == L) return;
    for (int k = 0; k < 28; k++) {
      const Mv& m = MV[M28[k]];
      if (m.ax == lastAx && m.lay <= lastLay) continue;
      path[depth] = M28[k];
      rec(mvC[k][c], mvF[k][f], p ^ m.wodd, depth + 1, m.ax, m.lay);
    }
  }
  void reach(u32 q, int D, SetBits& out) {
    REQ(D >= 5 && D <= 12, "depth");
    std::fill(out.begin(), out.end(), 0);
    R = &out, L = D - 5, words = 0;
    rec(q / (2 * NFS), q / 2 % NFS, q & 1, 0, -1, -1);
  }
};
