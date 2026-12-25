// geo.h -- 4x4x4 geometry for this review, derived from integer coordinates.  Nothing is included from the project.
// geo_check.cpp compares the tables made here with ../up4.h entry by entry.
//
// A cubie sits at (x,y,z), each coordinate in {-3,-1,1,3}; x runs L->R, y D->U, z B->F.  Layer k of an axis = coordinate -3+2k.
// A turn or a whole-cube symmetry is stored as "destination" permutations of 24 corner stickers, 24 wing places, 24 centre spots
// and 96 stickers: what is at i goes to p[i].
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

namespace geo {
typedef std::array<int, 3> V3;
typedef std::pair<V3, V3> Sticker;  // place of the cubie, outward normal
struct Perm {
  u8 c[24], w[24], x[24], s[96];
  bool operator<(const Perm& o) const { return memcmp(this, &o, sizeof(Perm)) < 0; }
  bool operator==(const Perm& o) const { return !memcmp(this, &o, sizeof(Perm)); }
};
struct Mat {
  V3 r[3];  // rows
};
inline V3 mul(const Mat& m, const V3& v) {
  V3 o{};
  for (int i = 0; i < 3; i++)
    for (int k = 0; k < 3; k++) o[i] += m.r[i][k] * v[k];
  return o;
}
inline Mat mul(const Mat& a, const Mat& b) {
  Mat o{};
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      for (int k = 0; k < 3; k++) o.r[i][j] += a.r[i][k] * b.r[k][j];
  return o;
}
inline int det(const Mat& m) {
  const auto& a = m.r;
  return a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0]) +
         a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]);
}
// t quarter turns about axis ax; one quarter takes the next axis to the one after it
inline Mat turnMat(int ax, int t) {
  Mat q{};
  const int i = (ax + 1) % 3, j = (ax + 2) % 3;
  q.r[ax][ax] = 1;
  q.r[j][i] = 1;
  q.r[i][j] = -1;
  Mat m{};
  for (int k = 0; k < 3; k++) m.r[k][k] = 1;
  for (int k = 0; k < (t & 3); k++) m = mul(q, m);
  return m;
}
struct Move {
  int ax, i, j, t;  // layers i..j of axis ax, t quarter turns
};

struct Geo {
  std::vector<Sticker> stk, cor, cen;
  std::vector<V3> wing;
  std::map<Sticker, int> stkI, corI, cenI;
  std::map<V3, int> wingI;
  std::vector<Move> mv;   // the 63 block turns
  std::vector<Perm> mp;   // their permutations
  std::vector<Mat> symM;  // the 48 symmetries
  std::vector<Perm> sym;
  std::vector<int> det_;
  int face[24], partner[24], cubieOfCorner[24], wingStk[24][2];
  u32 LOW, HIGH, UD, RL, FB;       // sets of wing places / centre spots
  std::vector<u32> P12;            // the 12 patterns of colour B
  std::vector<int> rot, frame16;   // rows of sym: the 24 rotations; the 16 symmetries that keep the F/B axis
  std::vector<int> frame8;         // the 8 rotations among them
  static int big(const V3& p) { return (abs(p[0]) == 3) + (abs(p[1]) == 3) + (abs(p[2]) == 3); }

  template<class F> Perm perm(F g) const {  // g : Sticker -> Sticker
    Perm o;
    for (int i = 0; i < 96; i++) o.s[i] = stkI.at(g(stk[i]));
    for (int i = 0; i < 24; i++) {
      o.c[i] = corI.at(g(cor[i]));
      o.x[i] = cenI.at(g(cen[i]));
      o.w[i] = wingI.at(g(stk[wingStk[i][0]]).first);
    }
    return o;
  }
  Perm block(int ax, int i, int j, int t) const {
    const Mat m = turnMat(ax, t);
    return perm([&](const Sticker& s) {
      const int l = (s.first[ax] + 3) / 2;
      return l >= i && l <= j ? Sticker(mul(m, s.first), mul(m, s.second)) : s;
    });
  }
  Geo() {
    static const int CO[4] = {-3, -1, 1, 3};
    for (int ax = 0; ax < 3; ax++)
      for (int s = -1; s <= 1; s += 2)
        for (int a : CO)
          for (int b : CO) {
            V3 p, n{};
            p[ax] = 3 * s;
            p[ax == 0 ? 1 : 0] = a;
            p[ax == 2 ? 1 : 2] = b;
            n[ax] = s;
            stkI[{p, n}] = stk.size();
            stk.push_back({p, n});
            if (big(p) == 3) {
              corI[{p, n}] = cor.size();
              cor.push_back({p, n});
            } else if (big(p) == 1) {
              cenI[{p, n}] = cen.size();
              face[cen.size()] = 2 * ax + (s > 0);  // 0 L 1 R 2 D 3 U 4 B 5 F
              cen.push_back({p, n});
            } else if (!wingI.count(p)) wingI[p] = 0;
          }
    for (auto& w : wingI) {
      w.second = wing.size();
      wing.push_back(w.first);
    }
    std::set<V3> cp;
    for (auto& s : cor) cp.insert(s.first);
    for (int i = 0; i < 24; i++) {
      cubieOfCorner[i] = std::distance(cp.begin(), cp.find(cor[i].first));
      int k = 0;
      for (int j = 0; j < 96; j++)
        if (stk[j].first == wing[i]) wingStk[i][k++] = j;
      V3 q = wing[i];
      for (int& v : q)
        if (abs(v) == 1) v = -v;
      partner[i] = wingI.at(q);
    }
    for (int ax = 0; ax < 3; ax++)
      for (int i = 0; i < 4; i++)
        for (int j = i; j < 4 && j <= i + 1; j++)
          for (int t = 1; t < 4; t++) {
            mv.push_back({ax, i, j, t});
            mp.push_back(block(ax, i, j, t));
          }
    int p[3] = {0, 1, 2};
    do
      for (int s = 0; s < 8; s++) {
        Mat m{};
        for (int k = 0; k < 3; k++) m.r[k][p[k]] = s >> (2 - k) & 1 ? -1 : 1;
        symM.push_back(m);
        det_.push_back(det(m));
        sym.push_back(perm([&](const Sticker& x) { return Sticker(mul(m, x.first), mul(m, x.second)); }));
      }
    while (std::next_permutation(p, p + 3));
    RL = 0xFF;
    UD = 0xFF00;
    FB = 0xFF0000;
    for (int i = 0; i < 48; i++) {
      if (det_[i] == 1) rot.push_back(i);
      if (img(sym[i].x, FB) == FB) {
        frame16.push_back(i);
        if (det_[i] == 1) frame8.push_back(i);
      }
    }
    LOW = 1;
    for (bool more = true; more;) {
      more = false;
      for (size_t m = 0; m < mv.size(); m++)
        if (inH2(mv[m])) {
          const u32 n = LOW | img(mp[m].w, LOW);
          more |= n != LOW;
          LOW = n;
        }
    }
    HIGH = 0xFFFFFF ^ LOW;
    std::set<u32> pat{0xF0000};
    for (bool more = true; more;) {
      const size_t n = pat.size();
      for (u32 a : std::vector<u32>(pat.begin(), pat.end()))
        for (size_t m = 0; m < mv.size(); m++)
          if (inH2(mv[m])) pat.insert(img(mp[m].x, a));
      more = pat.size() > n;
    }
    P12.assign(pat.begin(), pat.end());
  }
  // the 29 old moves of merged stage 3: all half turns, quarter turns of the single layers L, R, D, U
  static bool inH2(const Move& m) { return m.t == 2 || (m.i == m.j && (m.i == 0 || m.i == 3) && m.ax != 2); }
  static u32 img(const u8* d, u32 s) {
    u32 o = 0;
    for (; s; s &= s - 1) o |= 1u << d[__builtin_ctz(s)];
    return o;
  }
  bool isP12(u32 b) const { return std::binary_search(P12.begin(), P12.end(), b); }
  int moveIndex(int ax, int i, int j, int t) const {
    for (size_t m = 0; m < mv.size(); m++)
      if (mv[m].ax == ax && mv[m].i == i && mv[m].j == j && mv[m].t == t) return m;
    abort();
  }
};
inline Perm then(const Perm& a, const Perm& b) {  // first a, then b
  Perm o;
  for (int i = 0; i < 24; i++) o.c[i] = b.c[a.c[i]], o.w[i] = b.w[a.w[i]], o.x[i] = b.x[a.x[i]];
  for (int i = 0; i < 96; i++) o.s[i] = b.s[a.s[i]];
  return o;
}
inline Perm inverse(const Perm& a) {
  Perm o;
  for (int i = 0; i < 24; i++) o.c[a.c[i]] = i, o.w[a.w[i]] = i, o.x[a.x[i]] = i;
  for (int i = 0; i < 96; i++) o.s[a.s[i]] = i;
  return o;
}
inline Perm identity() {
  Perm o;
  for (int i = 0; i < 24; i++) o.c[i] = o.w[i] = o.x[i] = i;
  for (int i = 0; i < 96; i++) o.s[i] = i;
  return o;
}
template<class A> int oddPerm(const A& p, int n) {  // by cycles
  u64 seen = 0;
  int s = 0;
  for (int i = 0; i < n; i++) {
    if (seen >> i & 1) continue;
    int len = 0;
    for (int j = i; !(seen >> j & 1); j = p[j]) seen |= 1ull << j, len++;
    s ^= (len - 1) & 1;
  }
  return s;
}
// The four compound moves.  k = 0: L and R both turned by +1 (R' L or R L'), 1: both by -1; 2, 3: D and U.
// Played as ONE block turn (the two inner layers, the other way) followed by a turn of the whole cube.
struct Compound {
  int ax, t;      // outer layers 0 and 3 of axis ax, both turned by t
  int inner;      // row of mv: the block turn that is made
  Perm turn;      // that block turn alone
  Mat regrip;     // the whole-cube turn that follows
  Perm all;       // both
};
inline std::vector<Compound> compounds(const Geo& G) {
  std::vector<Compound> v;
  for (int ax = 0; ax < 2; ax++)
    for (int t = 1; t < 4; t += 2) {
      Compound c;
      c.ax = ax;
      c.t = t;
      c.inner = G.moveIndex(ax, 1, 2, 4 - t);
      c.turn = G.mp[c.inner];
      c.regrip = turnMat(ax, t);
      c.all = then(c.turn, G.perm([&](const Sticker& s) { return Sticker(mul(c.regrip, s.first), mul(c.regrip, s.second)); }));
      v.push_back(c);
    }
  return v;
}
// a permutation of 24 places acting on sets of places (24-bit masks) by three table look-ups
struct SetMap {
  u32 t[3][256];
  SetMap() {}
  explicit SetMap(const u8* d) {
    for (int k = 0; k < 3; k++)
      for (u32 v = 0; v < 256; v++) t[k][v] = Geo::img(d, v << 8 * k);
  }
  u32 operator()(u32 s) const { return t[0][s & 255] | t[1][s >> 8 & 255] | t[2][s >> 16]; }
};
}  // namespace geo
