// blocks.h -- classes of centre configurations, axis blocks, and the lists of pushes ("keys") that make a row of S_(A+j) out of S_A.
//
// Rows.  Row x = all states (pi, x) for one centre configuration x; S_d(x) = the pi's at distance <= d.
//   S_d(y x) = y S_d(x) for the 64 symmetries y, so S_A is stored for one representative c*_k of each of the 2,520 classes, and only for
//   the pi's that are smallest under the stabiliser St(k) of c*_k.
// Keys.  A word w (first move first) that ends in row w x contributes w^-1 S_A(w x) to S_(A+|w|)(x).  With w x = y c*_k this set is
//   T S_A(c*_k), T = w^-1 y; it depends only on k and on the coset T St(k).  Key = (k, smallest T s, s in St(k)).
#pragma once
#include <unordered_map>
#include <unordered_set>
#include "engine.h"
using std::string;

struct Key {
  u32 k, inv;
  P12 A, B;
  bool operator==(const Key& o) const { return !memcmp(this, &o, sizeof(Key)); }
  bool operator<(const Key& o) const { return k != o.k ? k < o.k : memcmp(this, &o, sizeof(Key)) < 0; }
  Tr tr() const { return Tr{A, B, (int)inv}; }
};
static_assert(sizeof(Key) == 32, "Key has no padding");
struct KeyHash {
  size_t operator()(const Key& a) const {
    u64 w[4], h = 0x1234567;
    memcpy(w, &a, 32);
    for (u64 x : w) {
      h = (h ^ x) * 0x9E3779B97F4A7C15ull;
      h ^= h >> 31;
    }
    return h;
  }
};
struct Cls {
  u32 rep;
  int orbit;
  vector<int> st, keep;  // symmetries that fix rep; those that also keep the axes
};
struct Space {
  Model& M;
  vector<Cls> C;
  vector<int> clsOf, symOf;  // configuration c = sym[symOf[c]] (rep of class clsOf[c])
  vector<Tr> minv;           // inverse transforms of the moves
  int mulS[64][64];          // sym[mulS[i][j]] = sym[i] after sym[j]
  explicit Space(Model& m) : M(m), clsOf(NC, -1), symOf(NC, -1) {
    for (int c = 0; c < NC; c++) {
      if (clsOf[c] >= 0) continue;
      Cls q;
      q.rep = c;
      q.orbit = 0;
      for (int i = 0; i < 64; i++) {
        u32 d = M.sym[i].c[c];
        if (clsOf[d] < 0) {
          clsOf[d] = C.size();
          symOf[d] = i;
          q.orbit++;
        }
        if ((int)d == c) {
          q.st.push_back(i);
          if (!M.sym[i].swapAxes) q.keep.push_back(i);
        }
      }
      CHECK(q.orbit * q.st.size() == 64, "orbit and stabiliser");
      C.push_back(q);
    }
    u64 all = 0;
    for (auto& q : C) all += q.orbit;
    CHECK(all == (u64)NC && all * NPI == ALL_STATES && C.size() == 2520, "classes");
    for (auto& m2 : M.moves) minv.push_back(invertT(m2.t));
    int g0 = -1;
    for (auto& q : C)
      if (q.orbit == 64) g0 = q.rep;
    CHECK(g0 >= 0, "no free orbit");
    for (int i = 0; i < 64; i++)
      for (int j = 0; j < 64; j++) {
        u32 t = M.sym[i].c[M.sym[j].c[g0]];
        mulS[i][j] = -1;
        for (int l = 0; l < 64; l++)
          if (M.sym[l].c[g0] == t) {
            CHECK(mulS[i][j] < 0 && M.sym[l].t == composeT(M.sym[i].t, M.sym[j].t), "symmetry group");
            mulS[i][j] = l;
          }
        CHECK(mulS[i][j] >= 0, "symmetry group is not closed");
      }
  }
  Key canon(int k, const Tr& T) const {
    Key b;
    bool first = true;
    for (int s : C[k].st) {
      Tr U = composeT(T, M.sym[s].t);
      Key q;
      q.k = k;
      q.inv = U.inv;
      q.A = U.A;
      q.B = U.B;
      if (first || q < b) b = q;
      first = false;
    }
    return b;
  }
  struct Node {
    u32 z;  // row reached by the word
    Tr U;   // inverse of the word
  };
  Key keyAt(const Node& n) const { return canon(clsOf[n.z], composeT(n.U, M.sym[symOf[n.z]].t)); }
  typedef std::unordered_set<Key, KeyHash> KS;
  // keys of all words that start at one of the nodes and use at most j further moves
  KS expand(const vector<Node>& start, int j) const {
    KS seen;
    vector<Node> fr;
    for (auto& n : start)
      if (seen.insert(keyAt(n)).second) fr.push_back(n);
    for (int d = 0; d < j; d++) {
      vector<Node> nx;
      for (auto& n : fr)
        for (size_t m = 0; m < M.moves.size(); m++) {
          Node q{M.moves[m].c[n.z], composeT(n.U, minv[m])};
          if (seen.insert(keyAt(q)).second) nx.push_back(q);
        }
      fr.swap(nx);
    }
    return seen;
  }
  vector<int> stab(u32 x) const {
    vector<int> s;
    for (int i = 0; i < 64; i++)
      if (M.sym[i].c[x] == x) s.push_back(i);
    return s;
  }
};

struct Blk {               // one orbit of rows under the moves of one axis (one block of each symmetry class of blocks)
  vector<u32> rows, base;  // base rows: up to the symmetries that keep every quad (their images need no storage)
  std::unordered_map<u32, std::pair<int, int>> at;  // row -> (base row, symmetry g): row = g(base)
  vector<int> rep, repSym;  // base row b = sym[repSym[b]] (base row rep[b]); rep = the one row of its class where the pushes are done
  vector<int> srep;         // the base rows that are their own rep
  vector<int> frow;         // one base row per class under the symmetries of the axis: the last union is evaluated here
};
static vector<Blk> makeBlocks(const Space& S, int ax, int sys) {
  const Model& M = S.M;
  vector<int> G, Q;
  for (int i = 0; i < 64; i++)
    if (ax == 2 || !M.sym[i].swapAxes) {
      G.push_back(i);
      if (structured(M.sym[i].t, sys)) Q.push_back(i);
    }
  for (auto& m : M.moves) CHECK(m.ax != ax || structured(m.t, sys), "axis move does not keep the quads");
  vector<char> seen(NC, 0);
  vector<Blk> R;
  size_t covered = 0;
  for (int c = 0; c < NC; c++) {
    if (seen[c]) continue;
    Blk b;
    std::set<u32> in{(u32)c};
    b.rows = {(u32)c};
    for (size_t i = 0; i < b.rows.size(); i++)
      for (auto& m : M.moves)
        if (m.ax == ax && in.insert(m.c[b.rows[i]]).second) b.rows.push_back(m.c[b.rows[i]]);
    for (int g : G)
      for (u32 x : b.rows) {
        covered += !seen[M.sym[g].c[x]];
        seen[M.sym[g].c[x]] = 1;
      }
    for (u32 x : b.rows) {
      if (b.at.count(x)) continue;
      int id = b.base.size();
      b.base.push_back(x);
      for (int g : Q) {
        u32 y = M.sym[g].c[x];
        if (in.count(y) && !b.at.count(y)) b.at[y] = {id, g};
      }
    }
    CHECK(b.at.size() == b.rows.size(), "base rows");
    std::map<int, int> byCls;
    std::map<u32, int> byAx;
    for (size_t i = 0; i < b.base.size(); i++) {
      u32 x = b.base[i];
      auto r = byCls.insert({S.clsOf[x], (int)i});
      b.rep.push_back(r.first->second);
      int y = -1;
      for (int s = 0; s < 64 && y < 0; s++)
        if (M.sym[s].c[b.base[r.first->second]] == x) y = s;
      CHECK(y >= 0, "representative");
      b.repSym.push_back(y);
      if (r.second) b.srep.push_back(i);
      u32 mn = ~0u;
      for (int g : G) mn = std::min(mn, M.sym[g].c[x]);
      if (byAx.insert({mn, (int)i}).second) b.frow.push_back(i);
    }
    R.push_back(b);
  }
  CHECK(covered == (size_t)NC, "blocks do not cover all configurations");
  return R;
}
// the pushes for one row x: lit[j] = keys of words with j+1 moves that need no shorter word (j < H-2), rest = the words of H-1 moves that do not
// begin with a move of the axis, one for each orbit of St(x)
struct Plan {
  vector<vector<Key>> lit;
  vector<Key> rest;
  size_t restAll = 0;
};
static Plan makePlan(const Space& S, u32 x, int ax, int H) {
  Plan p;
  Space::Node n0{x, IDT};
  Space::KS prev = S.expand({n0}, 0);
  for (int j = 1; j <= H - 2; j++) {
    Space::KS k = S.expand({n0}, j);
    vector<Key> v;
    for (auto& q : k)
      if (j == 1 || !prev.count(q)) v.push_back(q);  // the first list holds the row itself too
    std::sort(v.begin(), v.end());
    p.lit.push_back(v);
    prev.swap(k);
  }
  vector<Space::Node> ax1;
  for (size_t m = 0; m < S.M.moves.size(); m++)
    if (S.M.moves[m].ax == ax) ax1.push_back({S.M.moves[m].c[x], S.minv[m]});
  Space::KS cov = S.expand(ax1, H - 2);
  for (auto& q : prev) cov.insert(q);
  Space::KS all = S.expand({n0}, H - 1), done;
  vector<Key> v;
  for (auto& q : all)
    if (!cov.count(q)) v.push_back(q);
  std::sort(v.begin(), v.end());
  p.restAll = v.size();
  vector<int> st = S.stab(x);
  for (auto& q : v) {
    if (done.count(q)) continue;
    bool c = false;
    for (int s : st) {
      Key r = S.canon(q.k, composeT(S.M.sym[s].t, q.tr()));
      CHECK(r.k == q.k, "class");
      done.insert(r);
      c |= cov.count(r) > 0;
    }
    if (!c) p.rest.push_back(q);
  }
  return p;
}
// a chain of stabiliser elements s1, s2, ...: each one doubles the group generated so far (structured ones first)
static vector<int> doublingChain(const Space& S, const vector<int>& st, int sys) {
  int id = -1;
  for (int s : st)
    if (S.M.sym[s].t == IDT) id = s;
  CHECK(id >= 0, "identity");
  std::set<int> H{id};
  vector<int> out;
  while (H.size() < st.size()) {
    int pick = -1;
    bool ps = false;
    for (int s : st) {
      if (H.count(s)) continue;
      std::set<int> N = H;
      for (int h : H) N.insert(S.mulS[s][h]);
      bool ok = N.size() == 2 * H.size();
      for (int a : N)
        for (int b : N) ok = ok && N.count(S.mulS[a][b]);
      if (!ok) continue;
      bool q = structured(S.M.sym[s].t, sys);
      if (pick < 0 || (q && !ps)) pick = s, ps = q;
    }
    CHECK(pick >= 0, "no doubling element");
    std::set<int> N = H;
    for (int h : H) N.insert(S.mulS[pick][h]);
    H = N;
    out.push_back(pick);
  }
  return out;
}
