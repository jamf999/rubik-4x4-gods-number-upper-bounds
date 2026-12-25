// s2model.h -- stage 2 with 47 moves, as this review sees it.
//
// STATE (S, C, F, p).  S = the 12 places of the wings called low; C = the 8 spots of the U/D colours among the 16 spots off the F/B axis;
//   F = the 4 spots of colour B among the 8 on the F/B axis; p = parity of the wing permutation.
// MOVES.  The 43 block turns that keep the F/B spots, and the four compounds.
// GOALS.  S = LOW or HIGH, C = U/D or R/L spots, F one of the 12 patterns, p = 0: 48 states.
// SYMMETRY.  16 cube symmetries keep the F/B axis.  Besides, S, C and F may each be replaced by the complement: the goals stay goals and
//   the moves do not care.  So a state is (row, column): row = class of S under the 16 symmetries and the complement; column = (C up to
//   complement: 6,435, F up to complement: 35, p).
#pragma once
#include "geo.h"
#include "util.h"
using namespace geo;
struct S2Model {
  const Geo& G;
  std::vector<Perm> mv;    // 47 moves
  std::vector<int> id;     // 0..62 = row of Geo::mv, 63..66 = compound
  std::vector<int> odd;    // parity on the wings
  std::vector<SetMap> mw;  // on wing sets
  std::vector<Perm> sy;    // the 16 symmetries
  std::vector<u32> cls;    // for every 12-set of places: row << 4 | g, with g(S) = rep[row] or its complement
  std::vector<u32> rep, orb;
  std::vector<u16> cIdx;   // 16-bit mask with 8 bits -> 0..6434, the same for a set and its complement
  std::vector<u32> cRep;   // the one that holds spot 0
  u8 fIdx[256];            // 8-bit mask with 4 bits -> 0..34
  std::vector<u32> fRep;   // as a 24-bit mask
  int f12[6];              // the classes that hold the 12 patterns
  int is12[35];            // their number 0..5, or -1
  static const int NC = 6435, NF = 35;
  static constexpr u32 ALL = 0xFFFFFF;

  explicit S2Model(const Geo& g) : G(g) {
    for (size_t m = 0; m < G.mv.size(); m++)
      if (Geo::img(G.mp[m].x, G.FB) == G.FB) mv.push_back(G.mp[m]), id.push_back(m);
    NEED(mv.size() == 43, "43 block turns keep the F/B spots, not %zu", mv.size());
    int k = 63;
    for (auto& c : compounds(G)) mv.push_back(c.all), id.push_back(k++);
    for (auto& m : mv) {
      NEED(Geo::img(m.x, G.FB) == G.FB, "move");
      odd.push_back(oddPerm(m.w, 24));
      mw.push_back(SetMap(m.w));
    }
    for (int s : G.frame16) sy.push_back(G.sym[s]);
    // columns
    cIdx.assign(65536, 0xFFFF);
    for (u32 v = 1; v < 65536; v += 2)
      if (__builtin_popcount(v) == 8) {
        cIdx[v] = cIdx[v ^ 0xFFFF] = cRep.size();
        cRep.push_back(v);
      }
    memset(fIdx, 255, sizeof fIdx);
    for (u32 v = 1; v < 256; v += 2)
      if (__builtin_popcount(v) == 4) {
        fIdx[v] = fIdx[v ^ 255] = fRep.size();
        fRep.push_back(v << 16);
      }
    NEED(cRep.size() == NC && fRep.size() == NF, "columns");
    std::set<int> f;
    for (u32 b : G.P12) f.insert(fIdx[b >> 16]);
    NEED(f.size() == 6, "patterns");
    std::copy(f.begin(), f.end(), f12);
    for (int i = 0; i < 35; i++) is12[i] = -1;
    for (int i = 0; i < 6; i++) is12[f12[i]] = i;
    // rows
    std::vector<SetMap> sw;
    std::vector<int> inv;
    for (auto& a : sy) {
      sw.push_back(SetMap(a.w));
      const Perm b = inverse(a);
      inv.push_back(std::find(sy.begin(), sy.end(), b) - sy.begin());
      NEED(inv.back() < 16, "group");
    }
    cls.assign(1 << 24, ~0u);
    for (u32 s = 0; s < 1u << 24; s++) {
      if (__builtin_popcount(s) != 12 || cls[s] != ~0u) continue;
      const u32 row = rep.size();
      u32 n = 0;
      for (int a = 0; a < 16; a++)
        for (u32 t : {sw[a](s), ALL ^ sw[a](s)})
          if (cls[t] == ~0u) cls[t] = row << 4 | inv[a], n++;
      rep.push_back(s);
      orb.push_back(n);
    }
    u64 all = 0;
    for (u32 n : orb) all += n;
    NEED(all == 2704156, "rows");
  }
  int cOf(u32 C) const { return cIdx[C & 0xFFFF]; }
  int fOf(u32 F) const { return fIdx[F >> 16]; }
};
// the start states (F one of the 12 patterns) within some depth, stored by columns: bit "row" of column (i12 * 2 + p) * 6435 + c
struct StartTable {
  size_t words = 0;
  std::vector<u64> d;
  static size_t col(int i12, int p, int c) { return size_t(i12 * 2 + p) * S2Model::NC + c; }
  void size(const S2Model& M) {
    words = (M.rep.size() + 63) / 64;
    d.assign(words * 12 * S2Model::NC, 0);
  }
  const u64* column(size_t c) const { return &d[c * words]; }
  bool has(const S2Model& M, u32 S, u32 C, u32 F, int p) const {
    const u32 k = M.cls[S], row = k >> 4;
    const Perm& g = M.sy[k & 15];
    const int i = M.is12[M.fOf(Geo::img(g.x, F))];
    NEED(i >= 0, "not a start state");
    return column(col(i, p, M.cOf(Geo::img(g.x, C))))[row >> 6] >> (row & 63) & 1;
  }
  u64 count(const S2Model& M) const {
    u64 n = 0;
    for (size_t c = 0; c < 12 * S2Model::NC; c++) {
      const u64* q = column(c);
      for (size_t r = 0; r < M.rep.size(); r++)
        if (q[r >> 6] >> (r & 63) & 1) n += 4ull * M.orb[r];
    }
    return n;
  }
  void save(const std::string& fn) const {
    FILE* f = fopen((fn + ".tmp").c_str(), "wb");
    NEED(f && fwrite(d.data(), 8, d.size(), f) == d.size() && !fclose(f), "cannot write %s", fn.c_str());
    NEED(!rename((fn + ".tmp").c_str(), fn.c_str()), "rename");
  }
  void load(const S2Model& M, const std::string& fn) {
    size(M);
    FILE* f = fopen(fn.c_str(), "rb");
    NEED(f && fread(d.data(), 8, d.size(), f) == d.size() && fgetc(f) == EOF, "cannot read %s", fn.c_str());
    fclose(f);
  }
};
