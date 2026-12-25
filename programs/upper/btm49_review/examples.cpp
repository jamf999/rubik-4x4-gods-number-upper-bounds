// examples.cpp -- complete examples for replay.py: a scrambled cube, stage 1, stage 2 and the state at the start of stage 3.
//   examples dist                       layers of stage 1
//   examples bad PICKS SEED OUT         case (c): the cubes of "cert pick" (at a bad position), with six moves put in front so that stage 1 needs exactly 7
//   examples seven DIR N SEED OUT       case (b): cubes whose stage 1 needs 7; an ending and a labelling with a stage 2 of at most 8 (DIR/start8.bin)
//   examples random DIR N SEED OUT      case (a) and whatever comes: random cubes; stage 2 of at most 9 (DIR/start9.bin)
// OUT: number | 96 colours | tokens | state at the start of stage 3.  Tokens: m<row> a block turn, c<0..3> a compound, r<row> a turn of the whole
//   cube, "/" the end of a stage.  Lines with the same number belong to the same cube.
#include <functional>
#include "checker.h"
#include "s2model.h"
#include "stage1.h"

typedef Checker::Cube Cube;
struct Maker {
  const Geo& G;
  const S3Model& M;
  const Checker& K;
  const Stage1& S1;
  std::vector<int> inv;  // row of the inverse block turn
  Maker(const Geo& g, const S3Model& m, const Checker& k, const Stage1& s) : G(g), M(m), K(k), S1(s) {
    for (auto& a : G.mv) inv.push_back(G.moveIndex(a.ax, a.i, a.j, 4 - a.t));
  }
  u32 spots(const Cube& c, int a, int b = -1) const {
    u32 s = 0;
    for (int i = 0; i < 24; i++) {
      const int k = c.col[G.stkI.at(G.cen[i])];
      if (k == a || k == b) s |= 1u << i;
    }
    return s;
  }
  int dist(const Cube& c, int axis) const { return S1.dist(spots(c, 2 * axis, 2 * axis + 1), spots(c, 2 * axis)); }
  int least(const Cube& c) const { return std::min({dist(c, 0), dist(c, 1), dist(c, 2)}); }
  // the same cube with the colours and pieces called by the places they have in the solved cube turned by a rotation
  Cube rename(const Cube& c, const Perm& p) const {
    int f[6];
    for (int i = 0; i < 24; i++) f[G.face[i]] = G.face[p.x[i]];
    int q[8];
    for (int i = 0; i < 24; i++) q[G.cubieOfCorner[i]] = G.cubieOfCorner[p.c[i]];
    Cube d = c;
    for (auto& x : d.col) x = f[x];
    for (auto& x : d.wing) x = p.w[x];
    for (auto& x : d.corner) x = q[x];
    return d;
  }
  // six turns backwards from a cube one move before the end of stage 1, each one farther; if possible all three pairs of colours end at distance 7
  bool uphill(Cube& c, std::vector<int>& forward, std::mt19937_64& g, int tries, bool& all3) const {
    Cube best;
    std::vector<int> bestW;
    int bestMin = -1;
    for (int t = 0; t < tries && bestMin < 7; t++) {
      Cube x = c;
      std::vector<int> w;
      for (int d = dist(c, 2); d < 7; d++) {
        std::vector<int> up;
        for (int m = 0; m < 63; m++) {
          const SetMap& s = S1.mx[m];
          if (S1.dist(s(spots(x, 4, 5)), s(spots(x, 4))) == d + 1) up.push_back(m);
        }
        if (up.empty()) break;
        const int m = up[g() % up.size()];
        K.turn(x, G.mp[m]);
        w.push_back(inv[m]);
      }
      if (dist(x, 2) < 7) continue;
      const int l = least(x);
      if (l > bestMin) bestMin = l, best = x, bestW = w;
    }
    if (bestMin < 0) return false;
    c = best;
    forward.assign(bestW.rbegin(), bestW.rend());
    all3 = bestMin == 7;
    return true;
  }
};
static void put(FILE* f, int n, const Cube& c, const std::string& tokens, const State& s) {
  fprintf(f, "%d |", n);
  for (int j = 0; j < 96; j++) fprintf(f, " %d", c.col[j]);
  fprintf(f, " | %s |", tokens.c_str());
  for (int j = 0; j < 12; j++) fprintf(f, " %d", s.P[j]);
  fprintf(f, "  %d %d %d %d\n", s.u, s.r, s.f, s.b);
}
static std::string token(int w) { return (w < 63 ? "m" + std::to_string(w) : "c" + std::to_string(w - 63)) + " "; }

// explicit solutions of stage 2: a plain ball of radius 4 around the goals, and a search of up to 5 moves into it
struct Plain2 {
  const S2Model& M;
  const Geo& G;
  static const int LG = 23;
  std::vector<u64> h;
  std::vector<u8> dep;
  std::vector<SetMap> mx;
  std::vector<int> ax;
  static u64 pack(u32 S, u32 X, int p) { return (u64)S | (u64)(X & 0xFFFFFF) << 24 | (u64)p << 48; }
  u64 go(u64 k, int m) const { return pack(M.mw[m](k & 0xFFFFFF), mx[m](k >> 24 & 0xFFFFFF), (k >> 48 & 1) ^ M.odd[m]); }
  int find(u64 k) const {
    for (u64 s = k * 0x9E3779B97F4A7C15ull >> (64 - LG);; s = (s + 1) & ((1 << LG) - 1)) {
      if (h[s] == k) return dep[s];
      if (h[s] == ~0ull) return 99;
    }
  }
  explicit Plain2(const S2Model& m) : M(m), G(m.G), h(1 << LG, ~0ull), dep(1 << LG) {
    for (auto& a : M.mv) mx.push_back(SetMap(a.x));
    for (int i : M.id) ax.push_back(i < 63 ? G.mv[i].ax : (i - 63) / 2);
    std::vector<u64> cur, nx;
    size_t used = 0;
    auto add = [&](u64 k, int d) {
      u64 s = k * 0x9E3779B97F4A7C15ull >> (64 - LG);
      while (h[s] != ~0ull && h[s] != k) s = (s + 1) & ((1 << LG) - 1);
      if (h[s] == k) return;
      NEED(++used < (1u << LG) * 0.8, "table full");
      h[s] = k, dep[s] = d, nx.push_back(k);
    };
    for (u32 S : {G.LOW, G.HIGH})
      for (u32 C : {G.UD, G.RL})
        for (u32 F : G.P12) add(pack(S, C | F, 0), 0);
    for (int d = 0; d < 4; d++) {
      cur.swap(nx);
      nx.clear();
      for (u64 k : cur)
        for (int m = 0; m < 47; m++) add(go(k, m), d + 1);
    }
  }
  bool dfs(u64 k, int left, int last, std::vector<int>& path) const {
    const int d = find(k);
    if (d <= 4) {
      for (int e = d; e > 0; e--)
        for (int m = 0; m < 47; m++)
          if (find(go(k, m)) == e - 1) {
            path.push_back(m);
            k = go(k, m);
            break;
          }
      return true;
    }
    if (!left) return false;
    for (int m = 0; m < 47; m++) {
      if (last >= 0 && ax[m] == ax[last] && m <= last) continue;
      path.push_back(m);
      if (dfs(go(k, m), left - 1, m, path)) return true;
      path.pop_back();
    }
    return false;
  }
  bool solve(u32 S, u32 C, u32 F, int p, int most, std::vector<int>& path) const {
    for (int k = 0; k + 4 <= most; k++) {
      path.clear();
      if (dfs(pack(S, C | F, p), k, -1, path)) return true;
    }
    return false;
  }
};

int main(int ac, char** av) {
  guard(1.95, 8);
  NEED(ac >= 2, "usage: see the head of the file");
  const std::string mode = av[1];
  const Geo G;
  Stage1 S1(G);
  S1.search(mode == "dist");
  if (mode == "dist") {
    // one pair of colours alone may need 8.  Is there a cube on which all three pairs do?  Their three sets of spots would be disjoint.
    std::vector<u32> far;
    int most = 0;
    size_t n = 0;
    for (size_t i = 0; i < S1.setOf.size(); i++) {
      bool any = false;
      for (int j = 0; j < 70; j++) {
        most = std::max<int>(most, S1.d[i * 70 + j]);
        if (S1.d[i * 70 + j] > 7) any = true, n++;
      }
      if (any) far.push_back(S1.setOf[i]);
    }
    const std::set<u32> isFar(far.begin(), far.end());
    size_t two = 0, three = 0;
    for (u32 a : far)
      for (u32 b : far)
        if (!(a & b)) two++, three += isFar.count(0xFFFFFF ^ a ^ b);
    printf("one pair of colours needs at most %d moves; %zu states with %zu different sets Q need more than 7\n", most, n, far.size());
    printf("two pairs of colours can need more than 7 at once in %zu ways, all three in %zu\n", two, three);
    printf("RESULT examples dist: the best of the three pairs %s within 7 moves  [%.0f s]\n", three ? "is NOT always" : "is always", now());
    return three != 0;
  }
  const S3Model M(G, 33);
  const Checker K(G, M);
  const Maker A(G, M, K, S1);
  if (mode == "bad") {
    NEED(ac == 5, "usage");
    FILE *f = fopen(av[2], "r"), *o = fopen(av[4], "w");
    NEED(f && o, "files");
    char buf[4096];
    std::map<int, std::vector<std::string>> byCube;
    while (fgets(buf, sizeof buf, f)) byCube[atoi(buf)].push_back(buf);
    fclose(f);
    std::vector<std::vector<std::string>> cubes;
    for (auto& x : byCube) cubes.push_back(x.second);
    std::vector<std::string> text(cubes.size());
    std::atomic<int> three{0};
    std::mutex mu;
    par(cubes.size(), 1, [&](size_t i, size_t, int) {
      std::mt19937_64 g(atoll(av[3]) * 1000003 + i);
      Cube c;
      memset(&c, 0, sizeof c);
      std::vector<int> front;
      bool all3 = false;
      for (size_t l = 0; l < cubes[i].size(); l++) {
        std::vector<int> v;
        for (const char* p = cubes[i][l].c_str(); *p;) {
          if (*p >= '0' && *p <= '9') v.push_back(strtol(p, (char**)&p, 10));
          else p++;
        }
        NEED(v.size() == 2 + 96 + 11 + 16, "a line of the picks");
        if (!l) {
          for (int j = 0; j < 96; j++) c.col[j] = v[2 + j];
          NEED(A.dist(c, 2) == 1, "the cube is not one move before the end of stage 1");
          NEED(A.uphill(c, front, g, 20000, all3), "no way back to distance 7");
          three += all3;
        }
        std::string t;
        for (int m : front) t += token(m);
        t += token(v[98]) + "r" + std::to_string(v[99]) + " / ";
        for (int j = 0; j < 9; j++) t += token(v[100 + j]);
        State s;
        for (int j = 0; j < 12; j++) s.P[j] = v[109 + j];
        s.u = v[121], s.r = v[122], s.f = v[123], s.b = v[124];
        // the quarter turn of the cube, if it is needed
        Cube d = c;
        for (int m : front) K.turn(d, G.mp[m]);
        K.turn(d, G.mp[v[98]]), K.turn(d, G.sym[v[99]]);
        for (int j = 0; j < 9; j++) K.turn(d, K.move[v[100 + j]]);
        if (d.col[G.stkI.at(G.cen[8])] / 2 != 1) {
          int r = 0;
          while (!(G.sym[r] == K.quarter)) r++;
          t += "r" + std::to_string(r) + " ";
        }
        t += "/";
        std::lock_guard<std::mutex> lk(mu);
        put(o, i, c, t, s);
      }
    });
    NEED(!fclose(o), "cannot write");
    printf("RESULT examples bad: %zu cubes at bad positions, each with six moves in front; stage 1 needs 7 for the pair in use, and for all three pairs in %d  [%.0f s]\n",
           cubes.size(), (int)three, now());
    return 0;
  }
  NEED((mode == "seven" || mode == "random") && ac == 6, "usage: see the head of the file");
  const bool seven = mode == "seven";
  const S2Model M2(G);
  StartTable T;
  T.load(M2, std::string(av[2]) + (seven ? "/start8.bin" : "/start9.bin"));
  const Plain2 P2(M2);
  printf("tables ready  [%.0f s, %.2f GB]\n", now(), memNow() / 1e9);
  FILE* o = fopen(av[5], "w");
  NEED(o, "cannot write %s", av[5]);
  std::mutex mu;
  std::map<std::string, int> hist;
  std::atomic<int> three{0};
  const int N = atoi(av[3]);
  par(N, 1, [&](size_t i, size_t, int) {
    std::mt19937_64 g(atoll(av[4]) * 1000003 + i);
    for (;;) {  // until a cube fits
      Cube c;
      for (int j = 0; j < 96; j++) c.col[j] = K.faceOf(j);
      for (int j = 0; j < 24; j++) c.wing[j] = j;
      for (int j = 0; j < 8; j++) c.corner[j] = j;
      for (int j = 0; j < 200; j++) K.turn(c, G.mp[g() % 63]);
      Cube start = c;
      std::vector<int> one;
      bool all3 = false;
      Perm name = identity();
      if (seven) {
        // go down to one move before the end for the F/B colours, then back up to distance 7
        while (A.dist(c, 2) > 1) {
          int m;
          do m = g() % 63;
          while (S1.dist(S1.mx[m](A.spots(c, 4, 5)), S1.mx[m](A.spots(c, 4))) >= A.dist(c, 2));
          K.turn(c, G.mp[m]);
        }
        if (A.dist(c, 2) != 1 || !A.uphill(c, one, g, 20000, all3)) continue;
        start = c;
        three += all3;
        for (int m : one) K.turn(c, G.mp[m]);
      } else {
        // the pair of colours with the shortest stage 1; the solved cube is turned so that this pair is called B and F
        int best = 0;
        for (int ax = 1; ax < 3; ax++)
          if (A.dist(c, ax) < A.dist(c, best)) best = ax;
        std::vector<int> fit;
        for (int r : G.rot)
          if (Geo::img(G.sym[r].x, 0xFFu << 8 * best) == G.FB) fit.push_back(r);
        name = G.sym[fit[g() % fit.size()]];
        c = A.rename(c, name);
        while (A.dist(c, 2) > 1) {
          int m;
          do m = g() % 63;
          while (S1.dist(S1.mx[m](A.spots(c, 4, 5)), S1.mx[m](A.spots(c, 4))) >= A.dist(c, 2));
          K.turn(c, G.mp[m]);
          one.push_back(m);
        }
      }
      // all endings, all legal labellings: the first that the table accepts
      const int before = A.dist(c, 2);
      const u32 Q = A.spots(c, 4, 5), B = A.spots(c, 4), C = A.spots(c, 2, 3);
      const int p = oddPerm(c.wing, 24);
      u8 s0[12], t0[12];
      for (int h = 0; h < 24; h++) {
        const int k = c.wing[h];  // the wing with home k is at h
        if (G.LOW >> k & 1) s0[M.at[k]] = h;
        else t0[M.at[k]] = h;
      }
      bool ok = false;
      for (int m = before ? 0 : -1; m < (before ? 63 : 0) && !ok; m++)
        for (int r : G.rot) {
          const Perm h = m < 0 ? G.sym[r] : then(G.mp[m], G.sym[r]);
          if (Geo::img(h.x, Q) != G.FB || !G.isP12(Geo::img(h.x, B))) continue;
          for (u32 f = 0; f < 4096 && !ok; f++) {
            u8 a[12], b[12];
            u32 W = 0;
            for (int j = 0; j < 12; j++) a[j] = f >> j & 1 ? t0[j] : s0[j], b[j] = f >> j & 1 ? s0[j] : t0[j], W |= 1u << a[j];
            if (K.sign(a, b) != p) continue;
            const u32 S = Geo::img(h.w, W), C1 = Geo::img(h.x, C), F1 = Geo::img(h.x, B);
            const int p1 = p ^ oddPerm(h.w, 24);
            if (!T.has(M2, S, C1, F1, p1)) continue;
            std::vector<int> path;
            NEED(P2.solve(S, C1, F1, p1, seven ? 8 : 9, path), "the table promises a solution that the plain search does not find");
            ok = true;
            Cube d = c;
            if (m >= 0) K.turn(d, G.mp[m]);
            K.turn(d, G.sym[r]);
            std::string t;
            for (int x : one) t += token(x);
            if (m >= 0) t += token(m);
            t += "r" + std::to_string(r) + " / ";
            for (int x : path) K.turn(d, M2.mv[x]), t += token(M2.id[x]);
            if (d.col[G.stkI.at(G.cen[8])] / 2 != 1) {
              int q = 0;
              while (!(G.sym[q] == K.quarter)) q++;
              K.turn(d, K.quarter);
              t += "r" + std::to_string(q) + " ";
            }
            t += "/";
            const State s = K.state(d);
            std::lock_guard<std::mutex> l(mu);
            put(o, i, start, t, s);
            hist["stage 1: " + std::to_string(one.size() + (m >= 0)) + ", stage 2: " + std::to_string(path.size())]++;
          }
          if (ok) break;
        }
      if (ok) break;
      NEED(seven, "a random cube without a stage 2 of at most 9 moves");  // seven: a bad position by chance; take another cube
    }
  });
  NEED(!fclose(o), "cannot write");
  for (auto& h : hist) printf("  %s: %d cubes\n", h.first.c_str(), h.second);
  if (seven) printf("  all three pairs of colours need 7 in %d of them\n", (int)three);
  printf("RESULT examples %s: %d cubes  [%.0f s, peak %.2f GB]\n", mode.c_str(), N, now(), memPeak / 1e9);
}
