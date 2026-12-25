// check_model.cpp -- compares model.h (moves, goals, 64 symmetries and recolourings) with the sticker cube
#include <random>
#include "model.h"
#include "sticker.h"
using namespace std;
static stk::Cubie toCub(const V3& p) { return {(p[0] + 3) / 2, (p[1] + 3) / 2, (p[2] + 3) / 2}; }
struct St {
  P12 pi;
  u32 c;
  bool operator==(const St& o) const { return pi == o.pi && c == o.c; }
};
static stk::Seen toSeen(const Model& M, const St& s) {  // physical description of a model state
  stk::Seen r;
  for (int k = 0; k < 12; k++) {
    stk::Cubie a = toCub(M.lowPos[k]), b = toCub(M.highPos[s.pi[k]]);
    r.partner[a] = b;
    r.partner[b] = a;
  }
  int q[3] = {M.pat70[s.c / 1680], M.pat70[s.c / 24 % 70], M.patF[s.c / 2 % 12]};  // U/D, R/L, F/B: 1 = colour of the low side (D, L, B)
  int ax[3] = {1, 0, 2};
  for (int a = 0; a < 3; a++)
    for (int i = 0; i < 8; i++) {
      stk::Cubie c = toCub(M.spots[a][i]);
      auto& pl = stk::G.cub.at(c);
      CHECK(pl.size() == 1 && stk::G.P[pl[0]].ax == ax[a], "centre spot");
      r.centre[pl[0]] = q[a] >> i & 1 ? 0 : 3;
    }
  r.parity = s.c & 1;
  return r;
}
int main() {
  mt19937_64 rng(2026);
  for (int comp = 0; comp < 2; comp++) {
    Model M(2, comp);  // BTM: all 29 moves in one list
    vector<stk::Turn> T = stk::turnsH2();
    if (comp)
      for (auto& t : stk::compounds()) T.push_back(t);
    CHECK(T.size() == M.moves.size(), "number of moves");
    auto randomState = [&] {
      St s;
      s.pi = idP();
      for (int i = 11; i > 0; i--) swap(s.pi[i], s.pi[rng() % (i + 1)]);
      if (parityOf(s.pi)) swap(s.pi[0], s.pi[1]);
      s.c = rng() % NC;
      return s;
    };
    // moves: find the partner of every sticker turn on one state, then compare on many states
    vector<int> to(T.size(), -1);
    set<int> used;
    for (size_t i = 0; i < T.size(); i++) {
      vector<int> cand;
      for (size_t j = 0; j < M.moves.size(); j++) {
        bool ok = true;
        for (int r = 0; r < 40 && ok; r++) {
          St s = randomState();
          stk::Cube c = stk::build(toSeen(M, s));
          c.turn(T[i].q);
          ok = stk::look(c) == toSeen(M, St{applyT(M.moves[j].t, s.pi), M.moves[j].c[s.c]});
        }
        if (ok) cand.push_back(j);
      }
      CHECK(cand.size() == 1, "turn %s has %zu partners", T[i].name.c_str(), cand.size());
      to[i] = cand[0];
      used.insert(cand[0]);
      if (!comp)
        for (int met = 0; met < 3; met++) {  // costs: compare with a model built for the other metrics
          static vector<Model> all{Model(0), Model(1), Model(2)};
          int c = 0;
          for (auto* v : {&all[met].moves, &all[met].heavy})
            for (auto& m : *v)
              if (m.name == M.moves[cand[0]].name) c = m.cost;
          CHECK(c == T[i].cost(met), "cost of %s", T[i].name.c_str());
        }
    }
    CHECK(used.size() == T.size(), "not a bijection");
    // long random walks on one sticker cube, never rebuilt
    size_t n = 0;
    for (int w = 0; w < 60; w++) {
      St s = randomState();
      stk::Cube c = stk::build(toSeen(M, s));
      for (int i = 0; i < 50; i++) {
        int j = rng() % T.size();
        c.turn(T[j].q);
        s = St{applyT(M.moves[to[j]].t, s.pi), M.moves[to[j]].c[s.c]};
        CHECK(stk::look(c) == toSeen(M, s), "random walk");
        n++;
      }
    }
    printf("%zu moves: each sticker turn equals exactly one model move (40 states each), %zu steps of random walks agree%s\n", T.size(), n, comp ? "" : ", costs agree in all three metrics");
    // symmetries: the same map of space applied to places and to colours, times exchanges of opposite colours
    n = 0;
    for (auto& y : M.sym)
      for (int r = 0; r < 25; r++) {
        St s = randomState();
        stk::Cube c = stk::build(toSeen(M, s));
        auto f = [&](stk::Cubie v) {
          stk::Cubie o;
          for (int i = 0; i < 3; i++) o[i] = y.M[i][0] * v[0] + y.M[i][1] * v[1] + y.M[i][2] * v[2];
          return o;
        };
        // stickers keep their colour, places move; afterwards opposite colours are exchanged where the symmetry says so
        stk::Seen a = stk::look(c), b;
        for (auto& q : a.partner) {
          auto g = [&](const stk::Cubie& x) {
            stk::Cubie v = f({2 * x[0] - 3, 2 * x[1] - 3, 2 * x[2] - 3});
            return stk::Cubie{(v[0] + 3) / 2, (v[1] + 3) / 2, (v[2] + 3) / 2};
          };
          b.partner[g(q.first)] = g(q.second);
        }
        int ax[3] = {1, 0, 2};  // model axis number of U/D, R/L, F/B -> x, y, z
        int inv[3] = {1, 0, 2};
        for (auto& q : a.centre) {
          int p2 = stk::G.image(q.first, f);
          int side = q.second;
          if (y.flip[inv[stk::G.P[p2].ax]]) side = 3 - side;
          b.centre[p2] = side;
        }
        (void)ax;
        b.parity = a.parity;  // number of exchanged corners and edges: checked below by looking at a rebuilt cube
        St s2{applyT(y.t, s.pi), y.c[s.c]};
        CHECK(b == toSeen(M, s2), "symmetry differs");
        stk::look(stk::build(b));
        n++;
      }
    printf("64 symmetries and recolourings: %zu states agree\n", n);
    // the symmetries commute with solving: a turned cube, transformed, is the transformed cube turned by the image move (checked in model.h);
    // goals: the four model goals are finished cubes, and no other centre configuration with pi = identity is
    int good = 0;
    for (u32 c = 0; c < (u32)NC; c++) {
      bool fin = stk::finished(toSeen(M, St{idP(), c}));
      bool g = count(M.goals.begin(), M.goals.end(), c) > 0;
      CHECK(fin == g, "goal test differs");
      good += g;
    }
    for (int r = 0; r < 20000; r++) {
      St s = randomState();
      if (r & 1) s.c = M.goals[rng() % 4];
      if (s.pi == idP()) continue;
      CHECK(!stk::finished(toSeen(M, s)), "unpaired edges cannot be finished");
    }
    printf("goals: exactly %d of %d centre configurations are finished with paired edges\n", good, NC);
  }
  // a solved cube turned by outer layers only stays finished (it is a 3x3x3 then), any axis, also quarter turns of F and B
  stk::Cube c;
  for (int i = 0; i < 2000; i++) {
    int ax = rng() % 3, s = rng() % 2 ? 3 : 0;
    c.turn(stk::layerTurn(ax, s, s, 1 + rng() % 3));
    CHECK(stk::finished(stk::look(c)), "outer turns must keep a finished cube finished");
  }
  printf("2000 outer turns keep the solved cube finished\n");
}
