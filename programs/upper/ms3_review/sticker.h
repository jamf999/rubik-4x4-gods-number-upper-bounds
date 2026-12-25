// sticker.h -- the 4x4x4 as 96 real stickers.  Written separately: nothing is shared with model.h (other coordinates, other tables).
//
// A sticker place = a cubie (x, y, z in 0..3; x: left -> right, y: down -> up, z: back -> front) and the side it looks to.
// Cube.s[p] = home place of the sticker that is now at place p.  A turn moves whole layers of stickers in space.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <vector>
namespace stk {
struct Place {
  int x[3];      // cubie
  int ax, side;  // looks along axis ax, side 0 (low) or 3 (high)
};
typedef std::array<int, 3> Cubie;
#define SCHECK(c, msg)                              \
  do {                                              \
    if (!(c)) {                                     \
      printf("FATAL sticker model: %s\n", msg);     \
      exit(1);                                      \
    }                                               \
  } while (0)

struct Geo {
  std::vector<Place> P;                 // 96 places
  std::map<std::array<int, 5>, int> id;  // (x, y, z, axis, side) -> place
  std::map<Cubie, std::vector<int>> cub;  // cubie -> its places
  Geo() {
    for (int ax = 0; ax < 3; ax++)
      for (int side = 0; side <= 3; side += 3)
        for (int a = 0; a < 4; a++)
          for (int b = 0; b < 4; b++) {
            Place p;
            p.ax = ax;
            p.side = side;
            p.x[ax] = side;
            p.x[(ax + 1) % 3] = a;
            p.x[(ax + 2) % 3] = b;
            id[{p.x[0], p.x[1], p.x[2], ax, side}] = P.size();
            cub[{p.x[0], p.x[1], p.x[2]}].push_back(P.size());
            P.push_back(p);
          }
    SCHECK(P.size() == 96 && cub.size() == 56, "96 stickers on 56 cubies");
  }
  // image of a place under a map of space given on doubled, centred coordinates (2x - 3)
  template<class F> int image(int p, F f) const {
    Cubie c = {2 * P[p].x[0] - 3, 2 * P[p].x[1] - 3, 2 * P[p].x[2] - 3}, n = {0, 0, 0};
    n[P[p].ax] = P[p].side ? 1 : -1;
    c = f(c);
    n = f(n);
    int ax = n[0] ? 0 : n[1] ? 1 : 2;
    return id.at({(c[0] + 3) / 2, (c[1] + 3) / 2, (c[2] + 3) / 2, ax, n[ax] > 0 ? 3 : 0});
  }
};
static const Geo G;
static Cubie quarter(Cubie v, int ax, int t) {  // t quarter turns, clockwise seen from the high end of the axis
  int a = (ax + 1) % 3, b = (ax + 2) % 3;
  while (t--) {
    int va = v[a];
    v[a] = v[b];
    v[b] = -va;
  }
  return v;
}
typedef std::vector<int> Perm;  // place -> place
static Perm layerTurn(int ax, int from, int to, int t) {
  Perm q(96);
  for (int p = 0; p < 96; p++) q[p] = G.P[p].x[ax] >= from && G.P[p].x[ax] <= to ? G.image(p, [&](Cubie v) { return quarter(v, ax, t); }) : p;
  return q;
}
static Perm then(const Perm& a, const Perm& b) {  // first a, then b
  Perm r(96);
  for (int i = 0; i < 96; i++) r[i] = b[a[i]];
  return r;
}
struct Turn {
  std::string name;
  int ax, width, outer;  // number of layers; contains an outer layer
  Perm q;
  int cost(int metric) const { return metric == 0 ? width : metric == 1 ? (outer ? 1 : 2) : 1; }
};
static std::vector<Turn> turnsH2() {  // every block of layers by a half turn; single outer layers of the x and y axes also by quarter turns
  std::vector<Turn> r;
  static const char* AX = "xyz";
  for (int ax = 0; ax < 3; ax++)
    for (int a = 0; a < 4; a++)
      for (int b = a; b < 4; b++) {
        if (b - a > 1) continue;  // the 63 block moves have one or two layers
        for (int t = 1; t < 4; t++) {
          bool out = a == 0 || b == 3;
          if (t != 2 && !(a == b && out && ax != 2)) continue;
          char nm[40];
          snprintf(nm, sizeof nm, "%c%d-%d.%d", AX[ax], a, b, t);
          r.push_back(Turn{nm, ax, b - a + 1, out, layerTurn(ax, a, b, t)});
        }
      }
  SCHECK(r.size() == 29, "29 turns");
  return r;
}
static std::vector<Turn> compounds() {  // both outer layers of the x or of the y axis turned the same way in space: R L', L R', U D', D U'
  std::vector<Turn> r;
  for (int ax = 0; ax < 2; ax++)
    for (int t = 1; t < 4; t += 2) r.push_back(Turn{std::string(ax ? "UD'" : "RL'") + (t == 1 ? "" : "^-1"), ax, 2, 1, then(layerTurn(ax, 0, 0, t), layerTurn(ax, 3, 3, t))});
  return r;
}

struct Cube {
  std::vector<int> s;
  Cube() : s(96) {
    for (int i = 0; i < 96; i++) s[i] = i;
  }
  void turn(const Perm& q) {
    std::vector<int> n(96);
    for (int i = 0; i < 96; i++) n[q[i]] = s[i];
    s.swap(n);
  }
};
static bool isWing(const Cubie& c) {
  int e = 0;
  for (int i = 0; i < 3; i++) e += c[i] == 0 || c[i] == 3;
  return e == 2;
}
static bool isCorner(const Cubie& c) {
  for (int i = 0; i < 3; i++)
    if (c[i] != 0 && c[i] != 3) return false;
  return true;
}
static Cubie mate(Cubie c) {  // the other wing of the same edge
  for (int i = 0; i < 3; i++)
    if (c[i] == 1 || c[i] == 2) c[i] = 3 - c[i];
  return c;
}
static Cubie cubieAt(int p) { return {G.P[p].x[0], G.P[p].x[1], G.P[p].x[2]}; }
template<class T> static int sgn(std::vector<T> v) {  // parity of the arrangement v (all different)
  int n = 0;
  for (size_t i = 0; i < v.size(); i++)
    for (size_t j = 0; j < i; j++) n ^= v[i] < v[j];
  return n;
}
// what stage 3 sees of a cube
struct Seen {
  std::map<Cubie, Cubie> partner;  // wing place -> place of the wing with the same two colours
  std::map<int, int> centre;       // centre place -> side (0 / 3) of its colour; the axis must be right
  int parity;                      // corners xor the edges of the wings in one orbit
  bool operator==(const Seen& o) const { return partner == o.partner && centre == o.centre && parity == o.parity; }
};
static std::set<Cubie> orbitOf(Cubie c) {  // orbit of a wing place under H2
  static const std::vector<Turn> T = turnsH2();
  std::set<Cubie> o{c};
  std::vector<Cubie> v{c};
  for (size_t i = 0; i < v.size(); i++)
    for (auto& t : T) {
      Cubie d = cubieAt(t.q[G.cub.at(v[i])[0]]);
      if (o.insert(d).second) v.push_back(d);
    }
  return o;
}
static const std::set<Cubie>& orbitA() {  // the orbit with the front-left wing of the lower inner layer
  static const std::set<Cubie> o = orbitOf({0, 1, 3});
  return o;
}
static Seen look(const Cube& c) {
  Seen r;
  std::map<Cubie, Cubie> now;  // home -> place
  for (auto& q : G.cub)
    if (isWing(q.first)) {
      Cubie h = cubieAt(c.s[q.second[0]]);
      SCHECK(cubieAt(c.s[q.second[1]]) == h, "the two stickers of a wing stay together");
      now[h] = q.first;
    }
  SCHECK(now.size() == 24, "24 wings");
  for (auto& q : now) r.partner[q.second] = now.at(mate(q.first));
  std::vector<Cubie> cor, low;
  for (auto& q : G.cub) {
    if (isCorner(q.first)) cor.push_back(cubieAt(c.s[q.second[0]]));
    if (isWing(q.first) && orbitA().count(q.first)) {
      Cubie h = cubieAt(c.s[q.second[0]]);
      low.push_back(std::min(h, mate(h)));  // its edge
    }
    if (q.second.size() == 1) {
      const Place &p = G.P[q.second[0]], &h = G.P[c.s[q.second[0]]];
      SCHECK(p.ax == h.ax, "a centre is on another axis");
      r.centre[q.second[0]] = h.side;
    }
  }
  SCHECK(cor.size() == 8 && low.size() == 12 && r.centre.size() == 24, "pieces");
  // reference arrangements: the solved cube
  std::vector<Cubie> cor0, low0;
  for (auto& q : G.cub) {
    if (isCorner(q.first)) cor0.push_back(q.first);
    if (isWing(q.first) && orbitA().count(q.first)) low0.push_back(std::min(q.first, mate(q.first)));
  }
  r.parity = sgn(cor) ^ sgn(cor0) ^ sgn(low) ^ sgn(low0);
  return r;
}
static bool finished(const Seen& a) {  // edges paired, every side one colour, a centre frame that is a rotation of the solved one, no parity
  for (auto& q : a.partner)
    if (q.second != mate(q.first)) return false;
  int sw[3] = {0, 0, 0};
  for (int ax = 0; ax < 3; ax++) {
    std::set<int> v;
    for (auto& q : a.centre)
      if (G.P[q.first].ax == ax) v.insert(q.second == G.P[q.first].side ? 0 : 1);
    if (v.size() != 1) return false;
    sw[ax] = *v.begin();
  }
  return (sw[0] + sw[1] + sw[2]) % 2 == 0 && !a.parity;
}
// a real cube that looks as described.  Wing places of orbit A get the wings of their own edge, the partners go where the description says.
static Cube build(const Seen& a) {
  Cube c;
  auto place = [&](const Cubie& home, const Cubie& to) {  // the rotation of space that takes home to the new place carries both stickers
    for (int r0 = 0; r0 < 4; r0++)
      for (int r1 = 0; r1 < 4; r1++)
        for (int r2 = 0; r2 < 4; r2++) {
          auto f = [&](Cubie v) { return quarter(quarter(quarter(v, 0, r0), 1, r1), 2, r2); };
          bool ok = true;
          for (int p : G.cub.at(home)) ok = ok && cubieAt(G.image(p, f)) == to;
          if (!ok) continue;
          for (int p : G.cub.at(home)) c.s[G.image(p, f)] = p;
          return;
        }
    SCHECK(false, "no rotation");
  };
  for (auto& q : a.partner)
    if (orbitA().count(q.first)) {
      SCHECK(!orbitA().count(q.second), "partners must be in different orbits");
      place(q.first, q.first);
      place(mate(q.first), q.second);
    }
  for (int ax = 0; ax < 3; ax++) {
    std::vector<int> stock[2];
    for (auto& q : a.centre)
      if (G.P[q.first].ax == ax) stock[G.P[q.first].side ? 1 : 0].push_back(q.first);
    for (auto& q : a.centre)
      if (G.P[q.first].ax == ax) {
        auto& v = stock[q.second ? 1 : 0];
        SCHECK(!v.empty(), "four centres of every colour");
        c.s[q.first] = v.back();
        v.pop_back();
      }
  }
  if (look(c).parity != a.parity) {
    place({0, 0, 0}, {3, 0, 0});
    place({3, 0, 0}, {0, 0, 0});
  }
  std::vector<int> t = c.s;
  std::sort(t.begin(), t.end());
  for (int i = 0; i < 96; i++) SCHECK(t[i] == i, "every sticker once");
  SCHECK(look(c) == a, "the built cube does not look as described");
  return c;
}
}  // namespace stk
