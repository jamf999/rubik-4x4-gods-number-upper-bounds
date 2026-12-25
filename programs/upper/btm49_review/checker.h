// checker.h -- lines of the certificate file, coloured cubes, and what a solution of stages 1 + 2 has to satisfy (used by cert.cpp and examples.cpp)
#pragma once
#include <random>
#include "s3model.h"

struct Sol {
  int m, r;
  u32 W;
  int w[9];
};
struct Pos {
  int n;
  u32 C, B, Q;
  int p;
  u8 s[12], t[12];
  std::vector<Sol> sol;
};
static bool parse(const char* line, Pos& o) {
  std::vector<std::vector<long long>> part(1);
  std::vector<size_t> colon(1, 0);
  for (const char* c = line; *c && *c != '\n';) {
    if (*c == ' ') c++;
    else if (*c == '|') part.emplace_back(), colon.push_back(0), c++;
    else if (*c == ':') colon.back() = part.back().size(), c++;
    else {
      char* e;
      part.back().push_back(strtoll(c, &e, 10));
      if (e == c) return false;
      c = e;
    }
  }
  if (part[0].size() != 29 || part.size() < 2) return false;
  o.n = part[0][0], o.C = part[0][1], o.B = part[0][2], o.Q = part[0][3], o.p = part[0][4];
  for (int i = 0; i < 12; i++) o.s[i] = part[0][5 + 2 * i], o.t[i] = part[0][6 + 2 * i];
  o.sol.clear();
  for (size_t k = 1; k < part.size(); k++) {
    if (part[k].size() != 16 || colon[k] != 7) return false;
    Sol z;
    z.m = part[k][0], z.r = part[k][1], z.W = part[k][2];
    for (int i = 0; i < 9; i++) z.w[i] = part[k][7 + i];
    o.sol.push_back(z);
  }
  return true;
}
[[maybe_unused]] static std::vector<Pos> readAll(const char* fn) {
  FILE* f = fopen(fn, "r");
  NEED(f, "cannot read %s", fn);
  std::vector<std::string> l;
  char buf[4096];
  while (fgets(buf, sizeof buf, f)) l.push_back(buf);
  fclose(f);
  std::vector<Pos> v(l.size());
  par(l.size(), 1024, [&](size_t a, size_t b, int) {
    for (size_t i = a; i < b; i++) NEED(parse(l[i].c_str(), v[i]), "line %zu cannot be read", i + 1);
  });
  return v;
}

struct Checker {
  const Geo& G;
  const S3Model& M;
  std::vector<Perm> move;  // 0..62 block turns, 63..66 compounds
  std::vector<char> ok2;   // allowed in stage 2
  Perm quarter;            // the turn of the whole cube about F/B
  // where the two stickers of a wing go when the wing with home h is at place a (there is only one way), found with the block turns
  u8 wingAt[24][24][2];
  Checker(const Geo& g, const S3Model& m) : G(g), M(m) {
    for (size_t i = 0; i < G.mp.size(); i++) move.push_back(G.mp[i]), ok2.push_back(Geo::img(G.mp[i].x, G.FB) == G.FB);
    for (auto& c : compounds(G)) move.push_back(c.all), ok2.push_back(1);
    NEED(std::count(ok2.begin(), ok2.end(), 1) == 47, "47 moves");
    const Mat q = turnMat(2, 1);
    quarter = G.perm([&](const Sticker& s) { return Sticker(mul(q, s.first), mul(q, s.second)); });
    for (int h = 0; h < 24; h++) {
      std::map<int, std::pair<int, int>> at;
      std::vector<int> todo{h};
      at[h] = {G.wingStk[h][0], G.wingStk[h][1]};
      for (size_t i = 0; i < todo.size(); i++)
        for (auto& p : G.mp) {
          const int a = todo[i], b = p.w[a];
          const std::pair<int, int> s{p.s[at[a].first], p.s[at[a].second]};
          if (at.emplace(b, s).second) todo.push_back(b);
          else NEED(at[b] == s, "a wing fits a place in two ways");
        }
      NEED(at.size() == 24, "places of a wing");
      for (auto& x : at) wingAt[h][x.first][0] = x.second.first, wingAt[h][x.first][1] = x.second.second;
    }
  }
  int sign(const u8* s, const u8* t) const {  // (LOW home k -> s_k, partner -> t_k)
    u8 p[24];
    for (int i = 0; i < 12; i++) p[M.lo[i]] = s[i], p[M.hi[i]] = t[i];
    return oddPerm(p, 24);
  }
  static int cubieParity(const Geo& G, const Perm& p) {
    u8 q[8];
    for (int i = 0; i < 24; i++) q[G.cubieOfCorner[i]] = G.cubieOfCorner[p.c[i]];
    return oddPerm(q, 8);
  }
  // the whole way for variants of kind e; low[i], high[i] = the wings of pair i (their places in P) after the names are settled
  struct Way {
    Perm X;
    u8 low[12], high[12];
    State s;     // with u, r still empty; b for beta = 0
    int g;       // symmetry that gives the smallest image
    u64 key;     // that image | group
  };
  Way way(const Pos& o, const Sol& z, int e) const {
    Way y;
    const Perm* seq[11] = {&move[z.m], &G.sym[z.r]};
    for (int i = 0; i < 9; i++) seq[2 + i] = &move[z.w[i]];
    y.X = identity();
    for (auto* p : seq) y.X = then(y.X, *p);
    const u32 ud = e ? 0xFFFFFF ^ o.Q ^ o.C : o.C;
    if (Geo::img(y.X.x, ud) == G.RL) y.X = then(y.X, quarter);
    NEED(Geo::img(y.X.x, ud) == G.UD, "the U/D colours are not on two opposite faces");
    const bool onHigh = Geo::img(y.X.w, z.W) == G.HIGH;
    u8 x[12];
    memset(&y.s, 0, sizeof y.s);
    for (int i = 0; i < 12; i++) {
      const bool first = (z.W >> o.s[i] & 1) != onHigh;
      y.low[i] = first ? o.s[i] : o.t[i], y.high[i] = first ? o.t[i] : o.s[i];
      const int a = y.X.w[y.low[i]], b = y.X.w[y.high[i]];
      NEED((G.LOW >> a & 1) && (G.HIGH >> b & 1), "a pair is not split between LOW and HIGH");
      x[i] = M.at[a];
      y.s.P[x[i]] = M.at[b];
    }
    NEED(!oddPerm(y.s.P, 12), "an odd matching");
    y.s.f = Geo::img(y.X.x, o.B) >> 16;
    y.s.b = cubieParity(G, y.X) ^ oddPerm(x, 12);
    y.key = ~0ull;
    for (int g = 0; g < 16; g++) {
      const State t = S3Model::apply(M.symAct[g], y.s);
      const u64 k = S3Model::packP(t.P);
      if (k < y.key) y.key = k, y.g = g;
    }
    const State t = S3Model::apply(M.symAct[y.g], y.s);
    y.key = (y.key & ~0xFFFFull) | M.i6[t.f];
    return y;
  }
  // everything that a solution has to satisfy, piece by piece
  void rules(const Pos& o, const Sol& z) const {
    NEED(z.m >= 0 && z.m < 63 && z.r >= 0 && z.r < 48 && G.det_[z.r] == 1, "first move or turn of the cube");
    Perm X = then(move[z.m], G.sym[z.r]);
    NEED(Geo::img(X.x, o.Q) == G.FB && G.isP12(Geo::img(X.x, o.B)), "case %d: stage 1 does not end", o.n);
    u8 a[12], b[12];
    for (int i = 0; i < 12; i++) {
      const int k = (z.W >> o.s[i] & 1) + (z.W >> o.t[i] & 1);
      NEED(k == 1, "W does not take one wing of every pair");
      a[i] = z.W >> o.s[i] & 1 ? o.s[i] : o.t[i], b[i] = o.s[i] ^ o.t[i] ^ a[i];
    }
    NEED(sign(a, b) == o.p, "the labelling is not legal");
    for (int w : z.w) {
      NEED(w >= 0 && w < 67 && ok2[w], "a move that stage 2 does not have");
      X = then(X, move[w]);
    }
    const u32 S = Geo::img(X.w, z.W), C = Geo::img(X.x, o.C);
    NEED((S == G.LOW || S == G.HIGH) && (C == G.UD || C == G.RL) && G.isP12(Geo::img(X.x, o.B)) && !(o.p ^ oddPerm(X.w, 24)), "case %d: stage 2 does not end", o.n);
  }
  //------------------------------------------------------------------------------------------ a real cube
  struct Cube {
    u8 col[96];  // colour of every sticker, 0 L 1 R 2 D 3 U 4 B 5 F
    u8 wing[24], corner[8];  // the piece at each place, by its home
  };
  int faceOf(int sticker) const {
    const V3& n = G.stk[sticker].second;
    for (int k = 0; k < 3; k++)
      if (n[k]) return 2 * k + (n[k] > 0);
    abort();
  }
  // a cube that stands at the position, of a random variant.  Returns beta.
  int build(const Pos& o, int e, u32 dSet, u32 lSet, bool bIsB, std::mt19937_64& g, Cube& c) const {
    memset(c.col, 255, 96);
    // corners: as after 40 random turns of the outer layers
    Perm X = identity();
    for (int i = 0; i < 40; i++) {
      size_t m;
      do m = g() % 63;
      while (G.mv[m].i != G.mv[m].j || (G.mv[m].i != 0 && G.mv[m].i != 3));
      X = then(X, G.mp[m]);
    }
    if (g() & 1) X = then(X, G.mp[G.moveIndex(0, 0, 0, 1)]);
    for (int i = 0; i < 96; i++)
      if (Geo::big(G.stk[i].first) == 3) c.col[X.s[i]] = faceOf(i);
    for (int i = 0; i < 24; i++) c.corner[G.cubieOfCorner[X.c[i]]] = G.cubieOfCorner[i];
    const int kappa = cubieParity(G, X);
    // wings: pair i is a random edge; which of its two wings is which is random, but the whole permutation has parity p
    u8 edge[12], a[12], b[12];
    for (int i = 0; i < 12; i++) edge[i] = i;
    std::shuffle(edge, edge + 12, g);
    u8 q[24];
    for (int i = 0; i < 12; i++) {
      const bool f = g() & 1;
      a[i] = f ? o.s[i] : o.t[i], b[i] = f ? o.t[i] : o.s[i];
    }
    for (int z = 0; z < 2; z++) {
      for (int i = 0; i < 12; i++) q[M.lo[edge[i]]] = a[i], q[M.hi[edge[i]]] = b[i];
      if (oddPerm(q, 24) != o.p) std::swap(a[0], b[0]);
    }
    NEED(oddPerm(q, 24) == o.p, "parity of the wings");
    for (int h = 0; h < 24; h++) {
      c.wing[q[h]] = h;
      for (int k = 0; k < 2; k++) c.col[wingAt[h][q[h]][k]] = faceOf(G.wingStk[h][k]);
    }
    // centres
    const u32 ud = e ? 0xFFFFFF ^ o.Q ^ o.C : o.C, bSet = bIsB ? o.B : o.Q ^ o.B;
    for (int i = 0; i < 24; i++) {
      const u32 t = 1u << i;
      const int colour = o.Q & t ? (bSet & t ? 4 : 5) : ud & t ? (dSet & t ? 2 : 3) : (lSet & t ? 0 : 1);
      c.col[G.stkI.at(G.cen[i])] = colour;
    }
    for (int i = 0; i < 96; i++) NEED(c.col[i] < 6, "a sticker without a colour");
    int n[6] = {0};
    for (int i = 0; i < 96; i++) n[c.col[i]]++;
    for (int k : n) NEED(k == 16, "a colour does not have 16 stickers");
    return kappa ^ oddPerm(edge, 12);
  }
  void turn(Cube& c, const Perm& p) const {
    Cube d;
    for (int i = 0; i < 96; i++) d.col[p.s[i]] = c.col[i];
    for (int i = 0; i < 24; i++) d.wing[p.w[i]] = c.wing[i];
    for (int i = 0; i < 24; i++) d.corner[G.cubieOfCorner[p.c[i]]] = c.corner[G.cubieOfCorner[i]];
    c = d;
  }
  // the two colours of the wing at a place, from its stickers
  int edgeColours(const Cube& c, int place) const { return 1 << c.col[G.wingStk[place][0]] | 1 << c.col[G.wingStk[place][1]]; }
  // stage 3 state of a cube, read off its stickers and pieces
  State state(const Cube& c) const {
    State s;
    memset(&s, 0, sizeof s);
    for (int i = 0; i < 24; i++) {
      const int k = c.col[G.stkI.at(G.cen[i])];
      const int face = G.face[i];
      NEED(k / 2 == face / 2, "a centre is not on the axis of its colour");
      if (k == 0) s.r |= 1 << i;
      if (k == 2) s.u |= 1 << (i - 8);
      if (k == 4) s.f |= 1 << (i - 16);
    }
    std::map<int, int> high;
    for (int j = 0; j < 12; j++) high[edgeColours(c, M.hi[j])] = j;
    NEED(high.size() == 12, "the wings on HIGH do not belong to 12 edges");
    std::map<int, int> number;  // the edge with these colours, by the solved cube
    for (int k = 0; k < 12; k++) number[1 << faceOf(G.wingStk[M.lo[k]][0]) | 1 << faceOf(G.wingStk[M.lo[k]][1])] = k;
    u8 at[12];
    for (int i = 0; i < 12; i++) {
      const int k = edgeColours(c, M.lo[i]);
      NEED(high.count(k), "the wings on LOW and HIGH do not match");
      s.P[i] = high[k];
      at[number.at(k)] = i;
    }
    s.b = oddPerm(c.corner, 8) ^ oddPerm(at, 12);
    NEED(!oddPerm(c.wing, 24), "the wing permutation is odd");
    return s;
  }
};
