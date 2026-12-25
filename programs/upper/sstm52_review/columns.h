// columns.h -- stage 2 by columns.  A stage 2 state is (S, q) with S = low wing set (12 of 24 places) and column q = (C, F, p):
//   C = the 8 of the 16 x/y-axis centre spots that carry one of the two other colour pairs, F = the 4 of the 8 z spots of one colour of the
//   special pair, p = wing parity.  Moves: the 28 single-layer turns that keep the z spots.  Goals: S in {LOW, HIGH}, C in {x axis, y axis},
//   F one of the 12 stage 3 patterns, p = 0  (2*2*12 = 48 states).
// D(S,q) = distance to a goal (moves are closed under inverses, each costs 1).  D does not change under the 16 symmetries of the z axis, C <-> its
// complement in the 16 spots, F <-> complement in the 8 z spots, S <-> complement.
#pragma once
#include "pairing.h"
static const int NC = 12870, NF = 70, NQ = NC * NF * 2;
static u16 RK16[65536], RK8[256];
static u16 M16[NC];
static u8 M8[NF];
static vector<int> MV2;            // the 28 unit moves of stage 2
static vector<int> SYMZ;           // the 16 symmetries that keep the z axis
static inline u32 cMask(int ic) { return (u32)M16[ic] << 4; }
static inline u32 fMask(int jf) { return (u32)(M8[jf] & 15) | (u32)(M8[jf] >> 4) << 20; }
static inline int cIdx(u32 m) { return RK16[m >> 4 & 0xffff]; }
static inline int fIdx(u32 m) { return RK8[(m & 15) | (m >> 20) << 4]; }
static inline u32 qIdx(int ic, int jf, int p) { return ((u32)ic * NF + jf) * 2 + p; }
static inline u32 qOf(u32 C, u32 F, int p) { return qIdx(cIdx(C), fIdx(F), p); }
struct ColClass { u32 rep; int size; };
static vector<ColClass> CLS;       // orbits of columns under the 16 symmetries x complements
static vector<u16> QCLS;           // class of a raw column
static vector<u8> QSYM;            // a symmetry (index into RG) that takes the raw column to its representative up to complements

static void buildColumns() {
  NEED(AXS[2] == 0xf0000fu && (AXS[0] | AXS[1]) == 0x0ffff0u, "layout of the centre spots");
  int n = 0;
  for (int v = 0; v < 65536; v++) { RK16[v] = 0xffff; if (__builtin_popcount(v) == 8) M16[n] = v, RK16[v] = n++; }
  NEED(n == NC, "8-subsets");
  n = 0;
  for (int v = 0; v < 256; v++) { RK8[v] = 0xffff; if (__builtin_popcount(v) == 4) M8[n] = v, RK8[v] = n++; }
  NEED(n == NF, "4-subsets");
  for (int u = 0; u < 36; u++) if (UC[u](AXS[2]) == AXS[2]) MV2.push_back(u);
  for (int g = 0; g < 48; g++) if (GC[g](AXS[2]) == AXS[2]) SYMZ.push_back(g);
  NEED(MV2.size() == 28 && SYMZ.size() == 16, "stage 2 moves / symmetries");
  QCLS.assign(NQ, 0xffff), QSYM.assign(NQ, 0);
  const u32 XY = AXS[0] | AXS[1];
  for (int ic = 0; ic < NC; ic++) for (int jf = 0; jf < NF; jf++) for (int p = 0; p < 2; p++) {
    u32 q = qIdx(ic, jf, p);
    if (QCLS[q] != 0xffff) continue;
    const u16 k = CLS.size();
    int sz = 0;
    for (int g : SYMZ) {
      u32 C = GC[g](cMask(ic)), F = GC[g](fMask(jf));
      for (int c = 0; c < 4; c++) {
        u32 r = qOf(c & 1 ? C ^ XY : C, c & 2 ? F ^ AXS[2] : F, p);
        if (QCLS[r] == 0xffff) QCLS[r] = k, QSYM[r] = GINV[g], sz++;
        NEED(QCLS[r] == k, "classes overlap");
      }
    }
    CLS.push_back({q, sz});
  }
  u64 s = 0;
  for (auto& c : CLS) s += c.size;
  NEED(s == (u64)NQ && CLS.size() < 0xffff, "classes do not cover the columns");
}
static bool goalColumn(u32 q) {
  if (q & 1) return false;
  int jf = q / 2 % NF, ic = q / 2 / NF;
  return (cMask(ic) == AXS[0] || cMask(ic) == AXS[1]) && contains(PAT12, fMask(jf));
}

// Words of unit moves from a move list, one for each product of commuting turns (a word is a list of blocks about different consecutive
// axes; a block turns some layers of one axis).  Every product of at most L unit moves is the value of a listed word of cost <= that number.
struct Word { u8 n, m[7], odd; };
static vector<Word> wordsUpTo(const vector<int>& mv, int L) {
  struct Block { int ax, cost, odd; vector<int> m; };
  vector<Block> bl;
  std::set<int> have(mv.begin(), mv.end());
  for (int ax = 0; ax < 3; ax++) for (int c = 1; c < 256; c++) {
    Block b{ax, 0, 0, {}};
    bool ok = true;
    for (int l = 0; l < 4; l++) if (int t = c >> (2 * l) & 3) { int u = unitIndex(ax, l, t); ok &= have.count(u) > 0; b.m.push_back(u), b.cost++, b.odd ^= TU[u].wodd; }
    if (ok && b.cost <= L) bl.push_back(b);
  }
  vector<Word> out(1);
  out[0] = Word{0, {0}, 0};
  vector<int> last{-1};
  for (size_t i = 0; i < out.size(); i++) for (auto& b : bl) if (b.ax != last[i] && out[i].n + b.cost <= L) {
    Word w = out[i];
    for (int u : b.m) w.m[w.n++] = u;
    w.odd ^= b.odd;
    out.push_back(w), last.push_back(b.ax);
  }
  std::stable_sort(out.begin(), out.end(), [](const Word& a, const Word& b) { return a.n < b.n; });
  return out;
}
static Pm wordOn(const Word& w, bool wings) { Pm r; for (int i = 0; i < 24; i++) { int x = i; for (int k = 0; k < w.n; k++) x = (wings ? TU[w.m[k]].w : TU[w.m[k]].c)[x]; r[i] = x; } return r; }
static Pm inverseOf(const Pm& p) { Pm r; for (int i = 0; i < 24; i++) r[p[i]] = i; return r; }

// R4: raw states within 4 of a goal, by column.  R7: for each class representative the sets S within 7, only those without place 0 (the others are
// the complements).
static vector<u32> R4off, R4set;
static vector<u64> R7off;
static vector<u32> R7set;
static vector<Word> W3;
static vector<Pm> W3winv;  // inverse wing map of each word
static vector<Im> W3c;     // centre map of each word
static u64 rawWithin[5];
static inline u32 qAfter(u32 q, const Im& c, int odd) { return qOf(c(cMask(q / 2 / NF)), c(fMask(q / 2 % NF)), (q & 1) ^ odd); }
static void buildReach() {
  vector<vector<u32>> mq(28, vector<u32>(NQ));
  for (int k = 0; k < 28; k++) { const int u = MV2[k]; for (u32 q = 0; q < (u32)NQ; q++) mq[k][q] = qAfter(q, UC[u], TU[u].wodd); }
  vector<u64> all, cur;
  for (u32 q = 0; q < (u32)NQ; q++) if (goalColumn(q)) for (u32 S : {LOWS, ALL24 ^ LOWS}) cur.push_back((u64)q << 24 | S);
  std::sort(cur.begin(), cur.end());
  NEED(cur.size() == 48, "%zu goals", cur.size());
  all = cur, rawWithin[0] = 48;
  for (int d = 1; d <= 4; d++) {
    vector<u64> nx;
    for (u64 s : cur) for (int k = 0; k < 28; k++) nx.push_back((u64)mq[k][s >> 24] << 24 | UW[MV2[k]]((u32)s & ALL24));
    std::sort(nx.begin(), nx.end());
    nx.erase(std::unique(nx.begin(), nx.end()), nx.end());
    cur.clear();
    std::set_difference(nx.begin(), nx.end(), all.begin(), all.end(), std::back_inserter(cur));
    vector<u64> m;
    std::merge(all.begin(), all.end(), cur.begin(), cur.end(), std::back_inserter(m));
    all.swap(m);
    rawWithin[d] = all.size();
  }
  R4off.assign(NQ + 1, 0), R4set.resize(all.size());
  for (u64 s : all) R4off[(s >> 24) + 1]++;
  for (int q = 0; q < NQ; q++) R4off[q + 1] += R4off[q];
  for (size_t i = 0; i < all.size(); i++) R4set[i] = all[i] & ALL24;
  W3 = wordsUpTo(MV2, 3);
  W3winv.resize(W3.size()), W3c.resize(W3.size());
  for (size_t i = 0; i < W3.size(); i++) W3winv[i] = inverseOf(wordOn(W3[i], true)), W3c[i].set(wordOn(W3[i], false).data());
  vector<Im> wi(W3.size());
  for (size_t i = 0; i < W3.size(); i++) wi[i].set(W3winv[i].data());
  vector<vector<u32>> L(CLS.size());
  inParallel(CLS.size(), 16, [&](size_t k, int) {
    vector<u32>& v = L[k];
    const u32 q = CLS[k].rep;
    for (size_t i = 0; i < W3.size(); i++) {
      const u32 r = qAfter(q, W3c[i], W3[i].odd);
      for (u32 j = R4off[r]; j < R4off[r + 1]; j++) { u32 S = wi[i](R4set[j]); if (!(S & 1)) v.push_back(S); }
    }
    std::sort(v.begin(), v.end());
    v.erase(std::unique(v.begin(), v.end()), v.end());
    v.shrink_to_fit();
  });
  R7off.assign(CLS.size() + 1, 0);
  for (size_t k = 0; k < CLS.size(); k++) R7off[k + 1] = R7off[k] + L[k].size();
  R7set.resize(R7off.back());
  for (size_t k = 0; k < CLS.size(); k++) std::copy(L[k].begin(), L[k].end(), R7set.begin() + R7off[k]), vector<u32>().swap(L[k]);
}
// B |= sets S within (cost of the word) + 7 of a goal from column q, S without place 0 or its complement, for one word
static inline void addWord(Bits& B, u32 q, const Im& cen, int odd, const Pm& winv) {
  const u32 r = qAfter(q, cen, odd);
  const int k = QCLS[r], gi = GINV[QSYM[r]];
  // S'' in R7(rep) -> g^-1 S'' in R7(r) -> w^-1 g^-1 S''
  u8 m[24];
  for (int i = 0; i < 24; i++) m[i] = winv[RG[gi].w[i]];
  const Im f(m);
  for (u64 j = R7off[k], e = R7off[k + 1]; j < e; j++) put(B, f(R7set[j]));
}
static inline u64 rev64(u64 v) { return __builtin_bitreverse64(v); }
static void closeUnderComplement(Bits& B) { for (size_t i = 0; i < BW / 2; i++) { u64 a = B[i], b = B[BW - 1 - i]; B[i] = a | rev64(b), B[BW - 1 - i] = b | rev64(a); } }
static void reach10(u32 q, Bits& B) {  // all S with D(S,q) <= 10, as a set of masks
  std::fill(B.begin(), B.end(), 0);
  for (size_t i = 0; i < W3.size(); i++) addWord(B, q, W3c[i], W3[i].odd, W3winv[i]);
  closeUnderComplement(B);
}
