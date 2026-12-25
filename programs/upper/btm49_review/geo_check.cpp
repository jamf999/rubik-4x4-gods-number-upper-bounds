// geo_check.cpp -- compares geo.h with ../up4.h (the only place where up4.h is read), and settles point 1 on 96 stickers:
//   which block turns, followed by which turns of the whole cube, keep the space of merged stage 3.
#include "geo.h"
#include "util.h"
#include "../up4.h"
using namespace geo;
int main() {
  guard(1, 1);
  const Geo G;
  int bad = 0;
  auto ok = [&](bool c, const std::string& s) {
    printf("%s %s\n", c ? "ok   " : "WRONG", s.c_str());
    bad += !c;
  };
  bool e = G.mv.size() == NBM;
  for (int m = 0; m < NBM; m++) {
    const BM& b = BMV[m];
    e &= b.ax == G.mv[m].ax && b.i == G.mv[m].i && b.j == G.mv[m].j && b.t == G.mv[m].t;
    e &= !memcmp(b.c, G.mp[m].c, 24) && !memcmp(b.w, G.mp[m].w, 24) && !memcmp(b.x, G.mp[m].x, 24);
  }
  ok(e, "63 block turns = BMV");
  e = true;
  for (int s = 0; s < 48; s++) e &= SYM[s].det == G.det_[s] && !memcmp(SYM[s].c, G.sym[s].c, 24) && !memcmp(SYM[s].w, G.sym[s].w, 24) && !memcmp(SYM[s].x, G.sym[s].x, 24);
  ok(e, "48 symmetries = SYM");
  e = true;
  u32 low = 0;
  for (int i = 0; i < 24; i++) {
    e &= PARTNER[i] == G.partner[i] && FACE[i] == G.face[i] && CCUB[i] == G.cubieOfCorner[i];
    e &= WE[i] == (abs(G.wing[i][1]) == 1);
    if (!WCLASS[i]) low |= 1u << i;
  }
  ok(e && low == G.LOW, "PARTNER, FACE, CCUB, WCLASS; WE = 1 on the upright edges");
  ok(__builtin_popcount(G.LOW) == 12 && G.P12.size() == 12 && G.rot.size() == 24 && G.frame16.size() == 16 && G.frame8.size() == 8, "12 LOW places, 12 patterns, 24 rotations, 16 and 8 of them keep the F/B axis");
  {
    bool c = true;
    for (u32 b : G.P12) c &= G.isP12(G.FB ^ b);
    ok(c, "P12 is closed under the exchange of B and F");
  }
  // every stage 3 state: each pair has one wing on LOW and one on HIGH; U/D colours on U/D, R/L on R/L, F/B on F/B with a pattern of P12
  // a turn d keeps the space (up to exchanging the names low/high and the U/D and R/L roles) iff the following holds
  auto keeps = [&](const Perm& d, bool& strict) {
    const u32 l = Geo::img(d.w, G.LOW), u = Geo::img(d.x, G.UD), r = Geo::img(d.x, G.RL);
    if (Geo::img(d.x, G.FB) != G.FB || (u != G.UD && u != G.RL) || (r != G.UD && r != G.RL)) return false;
    for (u32 b : G.P12)
      if (!G.isP12(Geo::img(d.x, b))) return false;
    if (l != G.LOW && l != G.HIGH) return false;
    strict = l == G.LOW && u == G.UD;
    return true;
  };
  std::vector<int> H2, extra, none;
  bool eight = true, h2strict = true;
  std::map<int, std::vector<int>> grips;
  for (int m = 0; m < NBM; m++) {
    int n = 0;
    for (int r : G.rot) {
      bool st = false;
      if (keeps(then(G.mp[m], G.sym[r]), st)) n++, grips[m].push_back(r);
    }
    if (Geo::inH2(G.mv[m])) {
      H2.push_back(m);
      bool st = false;
      h2strict &= keeps(G.mp[m], st) && st;
    }
    if (!n) none.push_back(m);
    else {
      eight &= n == 8;
      if (!Geo::inH2(G.mv[m])) extra.push_back(m);
    }
  }
  ok(H2.size() == 29 && h2strict, "the 29 old moves keep the space as they are");
  ok(none.size() + 33 == 63 && extra.size() == 4 && eight, "with a turn of the whole cube allowed, exactly 33 of the 63 block turns keep it: the 29 and 4 more, each with 8 regrips");
  const auto C = compounds(G);
  bool same = C.size() == 4;
  for (auto& c : C) {
    same &= std::count(extra.begin(), extra.end(), c.inner) == 1;
    const Perm outer = then(G.mp[G.moveIndex(c.ax, 0, 0, c.t)], G.mp[G.moveIndex(c.ax, 3, 3, c.t)]);
    same &= outer == c.all;                                         // on all 96 stickers
    same &= mul(c.regrip, V3{1, 2, 3}) != V3{1, 2, 3} && det(c.regrip) == 1;
    bool corners = true;
    for (int i = 0; i < 24; i++) corners &= c.turn.c[i] == i;       // the block turn moves no corner
    int uniq = 0;
    for (int r : G.rot) uniq += then(c.turn, G.sym[r]) == outer;
    bool st = false;
    same &= corners && uniq == 1 && keeps(c.all, st) && st;
    printf("      axis %d: layers 1-2 turned by %d, whole cube by %d  =  layers 0 and 3 both turned by %d\n", c.ax, 4 - c.t, c.t, c.t);
  }
  ok(same, "the 4 more are the inner double slices of the x and y axes; with the right regrip each equals both outer layers turned the same way (R L' ..), on all 96 stickers, by one regrip only; it moves no corner; low/high and U/D, R/L stay as they are");
  // a regrip never changes which labellings are legal: LOW goes to a set that differs from LOW by an even number of pairs
  bool leg = true;
  for (int r : G.rot) {
    const u32 l = Geo::img(G.sym[r].w, G.LOW);
    int k = 0;
    for (int i = 0; i < 24; i++) k += (l >> i & 1) && !(G.LOW >> i & 1);
    leg &= k % 2 == 0;
    for (int i = 0; i < 24; i++) leg &= G.sym[r].w[G.partner[i]] == G.partner[G.sym[r].w[i]];
  }
  ok(leg, "every turn of the whole cube takes LOW to a set with an even number of HIGH places, and pairs of places to pairs");
  printf("%s\n", bad ? "RESULT: something is WRONG" : "RESULT: all geometry checks passed");
  return bad != 0;
}
