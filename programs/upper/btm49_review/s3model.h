// s3model.h -- merged stage 3 as this review sees it.
//
// STATE (P, u, r, f, b).
//   P: the low wing of a pair sits at lo[i], its high wing at hi[P[i]]  (lo = the 12 LOW places ascending, hi[i] = partner of lo[i]); P is even.
//   u: spots of colour D among the 8 U/D spots (4 of 8); r: spots of colour L among the 8 R/L spots; f: spots of colour B, one of the 12 patterns.
//   b: parity of the corners + parity of (pair -> i).  A finished state is a legal 3x3x3 iff b = 0.
// GOALS.  P = 1, every face of one colour, b = 0, and the colours stand as after a half turn of the whole cube: an even number of the three axes is
//   exchanged.  4 states.
// SYMMETRY.  16 cube symmetries keep the F/B axis (colours are renamed along, so goals stay goals); besides, two of the three sets u, r, f may be
//   replaced by their complements.  Together 64.
//   ROW  = P up to the 16 symmetries (the smallest of the 16 images, as a string of 12 numbers).
//   SLOT = (f up to complement: 6) x (u up to complement: 35) x (r: 70) x (b: 2) = 6 groups of 4,900; the complement of r absorbs the rest.
// STEP.  A product of moves of one axis, up to turns of the whole cube, with the least number of moves as its price.  A shortest solution is a
//   sequence of steps in which no two neighbours have the same axis.
#pragma once
#include <arm_neon.h>
#include "geo.h"
#include "util.h"
using namespace geo;
typedef uint8x16_t V16;

struct Step {
  int ax, price;
  std::vector<int> moves;  // rows of Geo::mv, or 63..66
  Perm p;
};
struct State {
  u8 P[12];
  u8 u, r, f, b;  // masks of 8 bits
  bool operator<(const State& o) const { return memcmp(this, &o, sizeof(State)) < 0; }
  bool operator==(const State& o) const { return !memcmp(this, &o, sizeof(State)); }
};
// what a step or a symmetry does to the pieces, in terms of the numbering above
struct Act {
  bool swapWing, swapSpot;  // exchanges LOW and HIGH; exchanges the U/D and the R/L spots
  u8 a[16], h[16];          // lo[i] -> lo[a[i]] (or hi[a[i]]),  hi[i] -> hi[h[i]] (or lo[h[i]])
  u8 au[16], hu[16];        // the inverses
  u8 u[256], r[256], f[256];  // images of sets of spots (u: of the U/D spots, wherever they go)
  int fix;                  // the colours have to be exchanged on one axis more
  int b;                    // parity it adds
};
struct S3Model {
  static const int NS = 29400, NG = 4900;
  const Geo& G;
  int lo[12], hi[12], at[24];
  std::vector<int> moveId;
  std::vector<Perm> moves;
  std::vector<Step> steps;     // by axis, then by price
  std::vector<Act> stepAct, symAct;  // symmetries: first those that keep LOW
  std::vector<int> symRow;     // row of Geo::sym
  u8 i70[256], s70[70], i35[256], s35[35], i6[256], s6[6];

  static int popc(u32 v) { return __builtin_popcount(v); }
  Act act(const Perm& p, bool symmetry) const {
    Act o;
    memset(&o, 0, sizeof o);
    const u32 low = Geo::img(p.w, G.LOW);
    NEED(low == G.LOW || low == G.HIGH, "LOW is broken up");
    o.swapWing = low == G.HIGH;
    for (int i = 0; i < 12; i++) o.a[i] = at[p.w[lo[i]]], o.h[i] = at[p.w[hi[i]]];
    for (int i = 12; i < 16; i++) o.a[i] = o.h[i] = i;
    for (int i = 0; i < 16; i++) o.au[o.a[i]] = i, o.hu[o.h[i]] = i;
    const u32 ud = Geo::img(p.x, G.UD);
    NEED((ud == G.UD || ud == G.RL) && Geo::img(p.x, G.FB) == G.FB, "spots are broken up");
    o.swapSpot = ud == G.RL;
    for (u32 v = 0; v < 256; v++) {
      const u32 x = Geo::img(p.x, v << 8), y = Geo::img(p.x, v), z = Geo::img(p.x, v << 16);
      o.u[v] = o.swapSpot ? x : x >> 8;
      o.r[v] = o.swapSpot ? y >> 8 : y;
      o.f[v] = z >> 16;
    }
    if (symmetry) {
      // the colours are renamed so that the solved cube stays solved: count the axes whose first face is taken to a second face
      const u32 g = Geo::img(p.x, 0x0F0F0F);
      o.fix = ((g & 255) != 0x0F) ^ ((g >> 8 & 255) != 0x0F) ^ ((g >> 16) != 0x0F);
    } else {
      NEED(!o.swapWing && !o.swapSpot, "a move breaks up LOW or the U/D spots");
      u8 q[8];
      for (int i = 0; i < 24; i++) q[G.cubieOfCorner[i]] = G.cubieOfCorner[p.c[i]];
      o.b = oddPerm(q, 8) ^ oddPerm(o.a, 12);
      NEED(!(oddPerm(o.a, 12) ^ oddPerm(o.h, 12)), "a move changes the parity of P");
    }
    return o;
  }
  // set: 33 = all moves, 29 = without the four compounds
  S3Model(const Geo& g, int set) : G(g) {
    NEED(set == 29 || set == 33, "move set");
    int k = 0;
    for (int i = 0; i < 24; i++)
      if (G.LOW >> i & 1) lo[k] = i, hi[k++] = G.partner[i];
    for (int i = 0; i < 12; i++) at[lo[i]] = at[hi[i]] = i;
    for (size_t m = 0; m < G.mv.size(); m++)
      if (Geo::inH2(G.mv[m])) moveId.push_back(m), moves.push_back(G.mp[m]);
    NEED(moves.size() == 29, "29 moves");
    std::vector<int> axis;
    for (int m : moveId) axis.push_back(G.mv[m].ax);
    if (set == 33) {
      int id = 63;
      for (auto& c : compounds(G)) moveId.push_back(id++), moves.push_back(c.all), axis.push_back(c.ax);
    }
    // sets of spots
    memset(i70, 255, 256), memset(i35, 255, 256), memset(i6, 255, 256);
    int n70 = 0, n35 = 0, n6 = 0;
    for (int v = 0; v < 256; v++) {
      if (popc(v) != 4) continue;
      i70[v] = n70, s70[n70++] = v;
      if (v & 1) {
        i35[v] = i35[v ^ 255] = n35, s35[n35++] = v;
        if (G.isP12(v << 16)) i6[v] = i6[v ^ 255] = n6, s6[n6++] = v;
      }
    }
    NEED(n70 == 70 && n35 == 35 && n6 == 6, "sets of spots");
    for (u32 b : G.P12) NEED(i6[b >> 16] != 255, "the 12 patterns are not closed under the exchange of B and F");
    // steps: products of moves of one axis, up to the turns of the whole cube about this axis that keep everything in place
    for (int ax = 0; ax < 3; ax++) {
      std::vector<Perm> regrip;
      for (int s : G.frame8) {
        const Mat& m = G.symM[s];
        if (m.r[ax][ax] == 1 && m.r[(ax + 1) % 3][(ax + 2) % 3] == 0) regrip.push_back(G.sym[s]);  // the half turn about the axis, and nothing
      }
      NEED(regrip.size() == 2, "regrips");
      auto cls = [&](const Perm& p) { return std::min(then(p, regrip[0]), then(p, regrip[1])); };
      std::map<Perm, int> seen;
      std::vector<Step> q{{ax, 0, {}, identity()}};
      seen[cls(identity())] = 0;
      for (size_t i = 0; i < q.size(); i++)
        for (size_t m = 0; m < moves.size(); m++) {
          if (axis[m] != ax) continue;
          Step s = q[i];
          s.price++;
          s.moves.push_back(moveId[m]);
          s.p = then(s.p, moves[m]);
          if (seen.emplace(cls(s.p), s.price).second) q.push_back(s);
        }
      NEED(q.size() == (ax == 2 ? 8u : 32u), "%zu steps on axis %d", q.size(), ax);
      steps.insert(steps.end(), q.begin() + 1, q.end());
    }
    for (auto& s : steps) stepAct.push_back(act(s.p, false));
    for (int z = 0; z < 2; z++)
      for (int s : G.frame16) {
        const Act a = act(G.sym[s], true);
        if (a.swapWing == (z == 1)) symAct.push_back(a), symRow.push_back(s);
      }
    NEED(symAct.size() == 16 && !symAct[7].swapWing && symAct[8].swapWing, "8 of 16 symmetries keep LOW");
  }
  State goal() const {
    State s;
    for (int i = 0; i < 12; i++) s.P[i] = i;
    s.u = s.r = s.f = 0x0F;
    s.b = 0;
    return s;
  }
  // a step or a symmetry, piece by piece (the plain version; the fast one is in s3.cpp)
  static State apply(const Act& t, const State& s) {
    State o;
    for (int i = 0; i < 12; i++) {
      if (t.swapWing) o.P[t.h[s.P[i]]] = t.a[i];
      else o.P[t.a[i]] = t.h[s.P[i]];
    }
    o.u = t.swapSpot ? t.r[s.r] : t.u[s.u];
    o.r = t.swapSpot ? t.u[s.u] : t.r[s.r];
    if (t.fix) o.r ^= 255;
    o.f = t.f[s.f];
    o.b = s.b ^ t.b;
    return o;
  }
  int slot(const State& s) const {  // the complements: f and u are brought to the set with the first spot
    const int k = !(s.f & 1) ^ !(s.u & 1);
    return (i6[s.f] * 35 + i35[s.u]) * 140 + 2 * i70[s.r ^ (k ? 255 : 0)] + s.b;
  }
  State ofSlot(const u8* P, int slot) const {
    State s;
    memcpy(s.P, P, 12);
    s.f = s6[slot / NG];
    s.u = s35[slot % NG / 140];
    s.r = s70[slot % 140 / 2];
    s.b = slot & 1;
    return s;
  }
  // P as a number of 16 hexadecimal digits (the last four are C D E F); comparing numbers = comparing strings
  static u64 pack(V16 v) {
    const V16 e = vuzp1q_u8(v, v), o = vuzp2q_u8(v, v);
    return __builtin_bswap64(vgetq_lane_u64(vreinterpretq_u64_u8(vsliq_n_u8(o, e, 4)), 0));
  }
  static u64 packP(const u8* P) {
    u8 t[16];
    memcpy(t, P, 12);
    for (int i = 12; i < 16; i++) t[i] = i;
    return pack(vld1q_u8(t));
  }
  static V16 unpack(u64 k) {
    const uint8x8_t b = vcreate_u8(__builtin_bswap64(k | 0xCDEF));
    const uint8x8x2_t z = vzip_u8(vshr_n_u8(b, 4), vand_u8(b, vdup_n_u8(15)));
    return vcombine_u8(z.val[0], z.val[1]);
  }
};
