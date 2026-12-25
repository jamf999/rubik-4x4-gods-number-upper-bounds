// dist33.cpp -- exact distances in merged stage 3 with 33 cost-1 moves: the 29 of H2 and the four compounds R L', R' L, U D', U' D.
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/dist33" dist33.cpp
//   nice -n 10 "$TMPDIR/dist33"                 layer sizes to depth 8, self-tests, the 224 states that need 15 with 29 moves
//   nice -n 10 "$TMPDIR/dist33" solve IN OUT    exact distance and a shortest solution for every state "pi(12) column" in IN
//   nice -n 10 "$TMPDIR/dist33" check IN        the same without solutions; lines "pi(12) column d" with a claimed distance d
//                                               (-d: farther than d; 100 + d: at most d)
//
// It shares only up4.h with ../merged_stage3.cpp (it comes from the recheck of an earlier bound; new are the four compounds, as permutations of all
// places, so that every check of the set-up covers them, larger tables and the main program).  The plain search without symmetry checks depths 0-6.
// STATE: mate[k] = high place that holds the partner of the wing on low place k (12!/2 matchings), cen = centre colours (70 x 70 x 12), b = one parity
//   bit.  The goals are the solved centres with the identity matching in four frames.  A solution is a list of move numbers: 0..62 = row of BMV, 63..66 = compound; compound
//   63 + 2*ax + (t == 3) is the inner double block of axis ax turned by 4 - t quarter turns and then the whole cube by t: both outer layers turned by t.
#include "../up4.h"
#include "guard.h"
#include <algorithm>
#include <array>
#include <cstring>
#include <map>
#include <random>
#include <set>
#include <string>
using namespace std;

struct St {
  u8 mate[12];
  u32 cen;
  u8 b;
};
static bool same(const St& x, const St& y) { return !memcmp(x.mate, y.mate, 12) && x.cen == y.cen && x.b == y.b; }
static vector<int> LOWP, HIGHP;  // places, ascending
static int lowOf[24], highOf[24];
static int oddv(vector<int> p) {
  int s = 0;
  for (size_t i = 0; i < p.size(); i++)
    while (p[i] != (int)i) {
      int j = p[i];
      swap(p[i], p[j]);
      s ^= 1;
    }
  return s;
}
struct Bits {  // a permutation of 24 spots acting on 24-bit sets
  u32 t[3][256];
  u32 operator()(u32 s) const { return t[0][s & 255] | t[1][s >> 8 & 255] | t[2][s >> 16]; }
};
static Bits bitsOf(const u8* d) {
  Bits r;
  for (int k = 0; k < 3; k++)
    for (int v = 0; v < 256; v++) {
      r.t[k][v] = 0;
      for (int i = 0; i < 8; i++)
        if (v >> i & 1) r.t[k][v] |= 1u << d[8 * k + i];
    }
  return r;
}
static int cornerOdd(const u8* c) {
  vector<int> p(8);
  for (int i = 0; i < 24; i++) p[CCUB[i]] = CCUB[c[i]];
  return oddv(p);
}

//---------------------------------------------------------------------------------------------------- moves
struct Mv {
  int id;  // row of BMV
  u8 lo[12], hi[12];
  Bits x;
  int b;
};
static vector<Mv> MV;
struct Perm {
  u8 c[24], w[24], x[24];
};
static Perm PM[NBM + 4];  // what every move does to all places
static void setupPerms() {
  for (int k = 0; k < NBM; k++) {
    memcpy(PM[k].c, BMV[k].c, 24);
    memcpy(PM[k].w, BMV[k].w, 24);
    memcpy(PM[k].x, BMV[k].x, 24);
  }
  auto row = [](int ax, int i, int j, int t) {
    for (int k = 0; k < NBM; k++)
      if (BMV[k].ax == ax && BMV[k].i == i && BMV[k].j == j && BMV[k].t == t) return k;
    stop("no such block turn");
  };
  for (int ax = 0; ax < 2; ax++)
    for (int t = 1; t < 4; t += 2) {
      const BM &a = BMV[row(ax, 0, 0, t)], &b = BMV[row(ax, 3, 3, t)], &in = BMV[row(ax, 1, 2, 4 - t)];
      Perm& p = PM[NBM + 2 * ax + (t == 3)];
      for (int i = 0; i < 24; i++) {
        p.c[i] = b.c[a.c[i]];
        p.w[i] = b.w[a.w[i]];
        p.x[i] = b.x[a.x[i]];
      }
      int regrips = 0;  // the inner block turn followed by a rotation is the same permutation of all places
      for (auto& s : SYM) {
        bool e = s.det == 1;
        for (int i = 0; i < 24; i++) e &= s.c[in.c[i]] == p.c[i] && s.w[in.w[i]] == p.w[i] && s.x[in.x[i]] == p.x[i];
        regrips += e;
      }
      NEED(regrips == 1, "a compound is not one block turn and a regrip");
    }
}
static bool inH2(const BM& m) { return m.t == 2 || (m.ax != 2 && m.i == m.j && (m.i == 0 || m.i == 3)); }
static St turned(const Mv& m, const St& s) {
  St o;
  for (int l = 0; l < 12; l++) o.mate[m.lo[l]] = m.hi[s.mate[l]];
  o.cen = m.x(s.cen);
  o.b = s.b ^ m.b;
  return o;
}
static string nameOf(int id) {
  if (id >= NBM) return vector<string>{"R'L", "RL'", "U'D", "UD'"}[id - NBM];  // t = 1: like L and D
  const BM& m = BMV[id];
  string s(1, "xyz"[m.ax]);
  s += char('0' + m.i);
  if (m.j > m.i) s += char('0' + m.j);
  return s + " +2-"[m.t];
}

//---------------------------------------------------------------------------------------------------- keys
static u8 rank70[256], rank12[256];
static vector<u8> un70, un12;
static u64 keyOf(const u8* mate, u32 cen, int b) {  // 40 bits of mate (two entries follow from the even parity) and 17 of centres and b
  u64 k = 0;
  for (int i = 0; i < 10; i++) k = k << 4 | mate[i];
  return k << 17 | ((((u64)rank70[cen & 255] * 70 + rank70[cen >> 8 & 255]) * 12 + rank12[cen >> 16]) * 2 + b);
}
static u64 rawKey(const St& s) { return keyOf(s.mate, s.cen, s.b); }
static St fromKey(u64 k) {
  St s;
  u32 c = k & 131071;
  k >>= 17;
  s.b = c & 1;
  c >>= 1;
  s.cen = (u32)un12[c % 12] << 16;
  c /= 12;
  s.cen |= (u32)un70[c % 70] << 8 | un70[c / 70];
  int left = 4095;
  for (int i = 9; i >= 0; i--) {
    s.mate[i] = k & 15;
    left &= ~(1 << (k & 15));
    k >>= 4;
  }
  s.mate[10] = __builtin_ctz(left);
  s.mate[11] = 31 - __builtin_clz(left);
  int inv = 0;
  for (int i = 0; i < 12; i++)
    for (int j = 0; j < i; j++) inv ^= s.mate[j] > s.mate[i];
  if (inv) swap(s.mate[10], s.mate[11]);
  return s;
}

//---------------------------------------------------------------------------------------------------- the 64 symmetries
struct Geo {  // phi on the wing places: mate'[l] = out[(swaps ? mate^-1 : mate)[in[l]]]
  int sym;
  bool swaps;
  u8 in[12], out[12];
  Bits x;
  vector<pair<int, u32>> colour;  // the four gammas that go with it: (symmetry number, bits of cen to flip)
};
static vector<Geo> GEO;
static St image(const Geo& g, int k, const St& s) {
  St o;
  u8 back[12];
  for (int l = 0; l < 12; l++) back[s.mate[l]] = l;
  for (int l = 0; l < 12; l++) o.mate[l] = g.out[(g.swaps ? back : s.mate)[g.in[l]]];
  o.cen = g.x(s.cen) ^ g.colour[k].second;
  o.b = s.b;
  return o;
}
static u64 classKey(const St& s, int* stab = nullptr) {  // smallest key among the 64 images; stab = how many symmetries fix the state
  u8 back[12];
  for (int l = 0; l < 12; l++) back[s.mate[l]] = l;
  u64 best = ~0ull;
  const Geo* tie[16];
  int n = 0;
  for (auto& g : GEO) {
    const u8* src = g.swaps ? back : s.mate;
    u64 k = 0;
    for (int l = 0; l < 12; l++) k = k << 4 | g.out[src[g.in[l]]];
    if (k < best) {
      best = k;
      n = 0;
    }
    if (k == best) tie[n++] = &g;
  }
  u8 mate[12];
  for (int l = 0; l < 12; l++) mate[l] = best >> (4 * (11 - l)) & 15;
  u64 r = ~0ull;
  int c = 0;
  for (int i = 0; i < n; i++) {
    u32 y = tie[i]->x(s.cen);
    for (auto& q : tie[i]->colour) {
      u64 k = keyOf(mate, y ^ q.second, s.b);
      if (k < r) {
        r = k;
        c = 0;
      }
      c += k == r;
    }
  }
  if (stab) *stab = c;
  return r;
}

//---------------------------------------------------------------------------------------------------- real cubes
struct Cube {
  int c[24], w[24], x[24];  // corner sticker, wing and centre colour at each place
};
static St stateOf(const Cube& q) {
  St s;
  int at[24];
  for (int i = 0; i < 24; i++) at[q.w[i]] = i;
  vector<int> edge(12), cor(8);
  for (int l = 0; l < 12; l++) {
    int h = q.w[LOWP[l]], p = highOf[at[PARTNER[h]]];
    NEED(p >= 0, "both wings of an edge on LOW places");
    s.mate[l] = p;
    edge[l] = lowOf[h] >= 0 ? lowOf[h] : lowOf[PARTNER[h]];
  }
  s.cen = 0;
  for (int i = 0; i < 24; i++) {
    NEED(q.x[i] / 2 == FACE[i] / 2, "a centre is off its axis");
    if (q.x[i] % 2 == 0) s.cen |= 1u << i;
    cor[CCUB[i]] = CCUB[q.c[i]];
  }
  s.b = oddv(edge) ^ oddv(cor);
  return s;
}
static Cube randomCube(mt19937_64& g) {  // any cube at the start of merged stage 3
  Cube q;
  vector<int> e(12), pi(12), c(8);
  for (int i = 0; i < 12; i++) e[i] = pi[i] = i;
  for (int i = 0; i < 8; i++) c[i] = i;
  shuffle(e.begin(), e.end(), g);
  shuffle(c.begin(), c.end(), g);
  shuffle(pi.begin(), pi.end(), g);
  if (oddv(pi)) swap(pi[0], pi[1]);
  for (int l = 0; l < 12; l++) {
    int h = LOWP[e[l]];
    if (g() & 1) h = PARTNER[h];
    q.w[LOWP[l]] = h;
    q.w[HIGHP[pi[l]]] = PARTNER[h];
  }
  for (int a = 0; a < 3; a++) {  // L/R and D/U spots: any 4 + 4; F/B spots: one of the 12 patterns
    u8 m = a < 2 ? un70[g() % 70] : un12[g() % 12];
    for (int i = 0; i < 8; i++) q.x[8 * a + i] = 2 * a + !(m >> i & 1);
  }
  for (int i = 0; i < 24; i++) {  // corners: cubies only, their twist plays no part here
    int k = CCUB[i];
    for (int j = 0; j < 24; j++)
      if (CCUB[j] == c[k]) q.c[i] = j;
  }
  return q;
}

//---------------------------------------------------------------------------------------------------- set-up
static vector<St> GOAL;
static int faceMap(const SY& s, int f) { return FACE[s.x[4 * f]]; }
static void setup() {
  for (int i = 0; i < 24; i++) {
    lowOf[i] = highOf[i] = -1;
    NEED(FACE[i] == i / 4, "centre order");
    if (WCLASS[i]) {
      highOf[i] = HIGHP.size();
      HIGHP.push_back(i);
    } else {
      lowOf[i] = LOWP.size();
      LOWP.push_back(i);
    }
  }
  memset(rank70, 255, 256);
  memset(rank12, 255, 256);
  for (int v = 0; v < 256; v++)
    if (__builtin_popcount(v) == 4) {
      rank70[v] = un70.size();
      un70.push_back(v);
    }
  setupPerms();
  for (int k = 0; k < NBM + 4; k++) {
    const Perm& m = PM[k];
    if (k < NBM && !inH2(BMV[k])) continue;
    Mv o;
    o.id = k;
    vector<int> p(12);
    for (int l = 0; l < 12; l++) {
      NEED(!WCLASS[m.w[LOWP[l]]] && WCLASS[m.w[HIGHP[l]]], "a move mixes LOW and HIGH");
      p[l] = o.lo[l] = lowOf[m.w[LOWP[l]]];
      o.hi[l] = highOf[m.w[HIGHP[l]]];
    }
    for (int i = 0; i < 24; i++) NEED(m.x[i] / 8 == i / 8, "a move takes a centre off its axis");
    o.x = bitsOf(m.x);
    o.b = oddv(p) ^ cornerOdd(m.c);
    MV.push_back(o);
  }
  NEED(MV.size() == 33, "33 moves");
  vector<u32> pat{0x0f0000};  // colour B on the B spots (16..19); its orbit under the moves
  for (size_t k = 0; k < pat.size(); k++)
    for (auto& m : MV) {
      u32 t = m.x(pat[k]);
      if (!count(pat.begin(), pat.end(), t)) pat.push_back(t);
    }
  sort(pat.begin(), pat.end());
  NEED(pat.size() == 12, "12 F/B patterns");
  for (u32 p : pat) {
    rank12[p >> 16] = un12.size();
    un12.push_back(p >> 16);
  }
  // goals: the solved cube turned by the rotations that keep each axis
  vector<int> half;
  for (int s = 0; s < 48; s++) {
    if (SYM[s].det != 1) continue;
    bool keep = true;
    for (int f = 0; f < 6; f++) keep &= faceMap(SYM[s], f) / 2 == f / 2;
    if (!keep) continue;
    half.push_back(s);
    Cube q;
    for (int i = 0; i < 24; i++) {
      q.c[SYM[s].c[i]] = i;
      q.w[SYM[s].w[i]] = i;
      q.x[SYM[s].x[i]] = FACE[i];
    }
    GOAL.push_back(stateOf(q));
  }
  NEED(half.size() == 4, "4 goals");
  // symmetries
  vector<int> sixteen;
  for (int s = 0; s < 48; s++)
    if (faceMap(SYM[s], 5) / 2 == 2) sixteen.push_back(s);
  NEED(sixteen.size() == 16, "16 symmetries keep the F/B axis");
  for (int s : sixteen) {
    const SY& y = SYM[s];
    Geo g;
    g.sym = s;
    g.swaps = WCLASS[y.w[LOWP[0]]];
    for (int i = 0; i < 12; i++) {
      int a = y.w[LOWP[i]], h = y.w[HIGHP[i]];
      if (!g.swaps) {
        NEED(lowOf[a] >= 0 && highOf[h] >= 0, "symmetry mixes LOW and HIGH");
        g.in[lowOf[a]] = i;
        g.out[i] = highOf[h];
      } else {
        NEED(highOf[a] >= 0 && lowOf[h] >= 0, "symmetry mixes LOW and HIGH");
        g.in[lowOf[h]] = i;
        g.out[i] = highOf[a];
      }
    }
    g.x = bitsOf(y.x);
    for (int c : sixteen) {  // gamma: phi = r gamma with r one of the four half turns
      bool ok = false;
      for (int r : half) {
        bool e = true;
        for (int i = 0; i < 24; i++) e &= SYM[r].w[SYM[c].w[i]] == y.w[i] && SYM[r].x[SYM[c].x[i]] == y.x[i] && SYM[r].c[SYM[c].c[i]] == y.c[i];
        ok |= e;
      }
      if (!ok) continue;
      u32 fl = 0;
      for (int f = 0; f < 6; f += 2) {
        int t = faceMap(SYM[c], f);
        if (t & 1) fl |= 255u << (8 * (t / 2));
      }
      g.colour.push_back({c, fl});
    }
    NEED(g.colour.size() == 4, "4 colour maps per geometric symmetry");
    GEO.push_back(g);
  }
  // checks: moves go to moves (identity of permutations), goals to goals, and the action is what happens to real cubes
  for (auto& g : GEO)
    for (auto& m : MV) {
      int hits = 0;
      for (auto& m2 : MV) {
        bool e = m.b == m2.b;
        const SY& y = SYM[g.sym];
        for (int i = 0; i < 24; i++)
          e &= y.w[PM[m.id].w[i]] == PM[m2.id].w[y.w[i]] && y.x[PM[m.id].x[i]] == PM[m2.id].x[y.x[i]] && y.c[PM[m.id].c[i]] == PM[m2.id].c[y.c[i]];
        hits += e;
      }
      NEED(hits == 1, "a symmetry does not send moves to moves");
    }
  for (auto& g : GEO)
    for (int k = 0; k < 4; k++) {
      set<u64> a, b;
      for (auto& s : GOAL) {
        a.insert(rawKey(s));
        b.insert(rawKey(image(g, k, s)));
      }
      NEED(a.size() == 4 && a == b, "a symmetry does not keep the goals");
    }
  mt19937_64 rng(4711);
  set<vector<u64>> distinct;
  vector<Cube> qs;
  for (int n = 0; n < 200; n++) qs.push_back(randomCube(rng));
  for (auto& g : GEO)
    for (int k = 0; k < 4; k++) {
      const SY &y = SYM[g.sym], &c = SYM[g.colour[k].first];
      vector<u64> im;
      for (auto& q : qs) {
        Cube o;
        for (int i = 0; i < 24; i++) {
          o.c[y.c[i]] = c.c[q.c[i]];
          o.w[y.w[i]] = c.w[q.w[i]];
          o.x[y.x[i]] = faceMap(c, q.x[i]);
        }
        St a = stateOf(o), b = image(g, k, stateOf(q));
        NEED(same(a, b), "a symmetry does not act as the cube does");
        im.push_back(rawKey(b));
        NEED(classKey(b) == classKey(stateOf(q)), "class key is not invariant");
      }
      distinct.insert(im);
    }
  NEED(distinct.size() == 64, "64 different symmetries");
  for (auto& q : qs)  // moves on states are moves on cubes; keys are reversible
    for (auto& m : MV) {
      Cube o;
      for (int i = 0; i < 24; i++) {
        o.c[PM[m.id].c[i]] = q.c[i];
        o.w[PM[m.id].w[i]] = q.w[i];
        o.x[PM[m.id].x[i]] = q.x[i];
      }
      NEED(same(stateOf(o), turned(m, stateOf(q))), "a move on states");
      NEED(same(fromKey(rawKey(stateOf(q))), stateOf(q)), "keys");
    }
  printf("set-up: 33 moves, 4 goals; 64 symmetries send moves to moves and goals to goals, and act as real cubes do (200 cubes each)\n");
}

//---------------------------------------------------------------------------------------------------- distances
static const int RADIUS = 8;
static Table* ball;
static vector<u64> LAYER;  // states per layer
static void buildBall() {
  ball = new Table(26);
  vector<u64> fr;
  for (auto& s : GOAL)
    if (ball->add(classKey(s), 0)) fr.push_back(classKey(s));
  for (int d = 0;; d++) {
    u64 states = 0;
    for (u64 k : fr) {
      int st;
      NEED(classKey(fromKey(k), &st) == k && 64 % st == 0, "representative");
      states += 64 / st;
    }
    LAYER.push_back(states);
    printf("  depth %d: %11llu states, %9zu classes\n", d, states, fr.size());
    if (d == RADIUS) break;
    vector<vector<u64>> nx(THREADS);
    parallel(fr.size(), 512, [&](size_t a, size_t b, int t) {
      for (size_t i = a; i < b; i++) {
        St s = fromKey(fr[i]);
        for (auto& m : MV) {
          u64 k = classKey(turned(m, s));
          if (ball->add(k, d + 1)) nx[t].push_back(k);
        }
      }
    });
    fr.clear();
    for (auto& v : nx) fr.insert(fr.end(), v.begin(), v.end());
  }
  printf("table: %llu classes within %d moves of the goals  [%.0f s, %.2f GB]\n", (u64)ball->used, RADIUS, secs(), footprint() / 1e9);
}
static int near(const St& s) { return ball->find(classKey(s)); }

struct Node {
  St s;
  u32 parent;
  u8 mv;
};
struct Result {
  int dist;  // exact if solved, else a lower bound: every state within `reach` moves was tested
  bool solved;
  vector<int> sol;  // indices in MV
  u64 tested;
};
// All states within `reach` moves of s are tested, nearest first; the first hit gives the exact distance.
static Result distance(const St& s, int reach, int radius = RADIUS) {
  Result R{0, false, {}, 0};
  auto withinKey = [&](u64 k) {
    int d = ball->find(k);
    return d >= 0 && d <= radius ? d : -1;
  };
  vector<vector<Node>> lay(1, {Node{s, 0, 255}});
  auto finish = [&](St x, vector<int> path) {  // walk down the table
    int d = near(x);
    while (d > 0) {
      bool ok = false;
      for (size_t k = 0; k < MV.size() && !ok; k++) {
        St y = turned(MV[k], x);
        if (near(y) == d - 1) {
          x = y;
          path.push_back(k);
          d--;
          ok = true;
        }
      }
      NEED(ok, "no way down");
    }
    St y = s;
    for (int k : path) y = turned(MV[k], y);
    bool g = false;
    for (auto& z : GOAL) g |= same(y, z);
    NEED(g, "a solution does not end at a goal");
    R.sol = path;
    R.dist = path.size();
    R.solved = true;
  };
  auto pathTo = [&](int r, size_t i) {
    vector<int> p;
    for (; r > 0; r--) {
      p.push_back(lay[r][i].mv);
      i = lay[r][i].parent;
    }
    reverse(p.begin(), p.end());
    return p;
  };
  R.tested = 1;
  if (withinKey(classKey(s)) >= 0) {
    finish(s, {});
    return R;
  }
  Table seen(reach > 5 ? 23 : 20);
  seen.add(classKey(s), 0);
  for (int r = 1; r <= reach; r++) {
    vector<Node>& prev = lay[r - 1];
    const bool keep = r < reach;  // the last layer is tested without being stored
    vector<vector<Node>> nx(THREADS);
    atomic<bool> hit(false);
    atomic<u64> cnt(0);
    Node win{};
    mutex mu;
    parallel(prev.size(), 64, [&](size_t a, size_t b, int t) {
      u64 c = 0;
      for (size_t i = a; i < b && !hit; i++)
        for (size_t k = 0; k < MV.size(); k++) {
          St y = turned(MV[k], prev[i].s);
          u64 key = classKey(y);
          if (keep && !seen.add(key, 0)) continue;
          c++;
          if (withinKey(key) >= 0) {
            lock_guard<mutex> l(mu);
            if (!hit) win = Node{y, (u32)i, (u8)k};
            hit = true;
            break;
          }
          if (keep) nx[t].push_back(Node{y, (u32)i, (u8)k});
        }
      cnt += c;
    });
    R.tested += cnt;
    if (hit) {
      vector<int> p = pathTo(r - 1, win.parent);
      p.push_back(win.mv);
      finish(win.s, p);
      NEED(R.dist == radius + r, "a first hit must lie on the rim of the table");
      return R;
    }
    if (keep) {
      lay.emplace_back();
      for (auto& v : nx) lay.back().insert(lay.back().end(), v.begin(), v.end());
    }
  }
  R.dist = radius + reach + 1;
  return R;
}
static string text(const vector<int>& p) {
  string s;
  for (int k : p) s += (s.empty() ? "" : " ") + nameOf(MV[k].id);
  return s;
}
static string ids(const vector<int>& p) {
  string s;
  for (int k : p) s += (s.empty() ? "" : " ") + to_string(MV[k].id);
  return s;
}

//---------------------------------------------------------------------------------------------------- the coding of merged_stage3.cpp
static vector<int> theirLow, theirHigh;
static St fromTheirs(const int* pi, int col) {
  St s;
  if (theirLow.empty())
    for (int e = 1; e >= 0; e--)
      for (int i = 0; i < 24; i++)
        if (!WCLASS[i] && WE[i] == e) {
          theirLow.push_back(i);
          theirHigh.push_back(PARTNER[i]);
        }
  for (int j = 0; j < 12; j++) s.mate[lowOf[theirLow[j]]] = highOf[theirHigh[pi[j]]];
  int c = col >> 1;
  s.b = col & 1;
  s.cen = (u32)un12[c % 12] << 16 | (u32)un70[c / 12 % 70] | (u32)un70[c / 840] << 8;  // column = ((UD*70 + RL)*12 + FB)*2 + b
  return s;
}
static void toTheirs(const St& s, int* pi, int& col) {
  for (int j = 0; j < 12; j++) {
    int h = HIGHP[s.mate[lowOf[theirLow[j]]]];
    pi[j] = find(theirHigh.begin(), theirHigh.end(), h) - theirHigh.begin();
  }
  col = ((rank70[s.cen >> 8 & 255] * 70 + rank70[s.cen & 255]) * 12 + rank12[s.cen >> 16]) * 2 + s.b;
}
static string theirs(const St& s) {
  int pi[12], c;
  toTheirs(s, pi, c);
  string r;
  for (int x : pi) r += to_string(x) + " ";
  return r + to_string(c);
}

static void selfTest() {
  // 1. plain search without symmetry to depth 6 against the table
  vector<u64> fr;
  Table seen(24);
  for (auto& s : GOAL)
    if (seen.add(rawKey(s), 0)) fr.push_back(rawKey(s));
  for (int d = 0; d <= 6; d++) {
    NEED(fr.size() == LAYER[d], "plain layer %d has %zu states", d, fr.size());
    atomic<u64> bad(0);
    parallel(fr.size(), 4096, [&](size_t a, size_t b, int) {
      for (size_t i = a; i < b; i++) bad += near(fromKey(fr[i])) != d;
    });
    NEED(!bad, "plain search and table disagree at depth %d", d);
    if (d == 6) break;
    vector<u64> nx;
    for (u64 k : fr)
      for (auto& m : MV) {
        u64 q = rawKey(turned(m, fromKey(k)));
        if (seen.add(q, 0)) nx.push_back(q);
      }
    fr.swap(nx);
  }
  // 2. the same states solved with the table cut at radius 8 and at radius 5: other meeting points, same distances
  mt19937_64 rng(99);
  map<int, int> seenAt;
  for (int n = 0; n < 60; n++) {
    St s = GOAL[rng() % 4];
    int len = 6 + rng() % 9;
    for (int i = 0; i < len; i++) s = turned(MV[rng() % MV.size()], s);
    Result a = distance(s, 5), b = distance(s, 5, 5);
    if (b.solved) {
      NEED(a.solved && a.dist == b.dist, "two radii, two distances");
      seenAt[a.dist]++;
    } else NEED(a.dist > 10, "missed by radius 5 but at distance %d", a.dist);
  }
  printf("self-tests: a plain search without symmetry gives the same depth for all states within 6 moves;\n  random states solved with the table cut "
         "at 8 and at 5 agree:");
  for (auto& x : seenAt) printf(" %d(x%d)", x.first, x.second);
  printf("  [%.0f s]\n", secs());
}

static St readState(const char*& p, bool& ok) {
  int v[13];
  for (int& x : v) {
    char* e;
    x = strtol(p, &e, 10);
    ok &= e != p;
    p = e;
  }
  return ok ? fromTheirs(v, v[12]) : St();
}
int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  guardMemory();
  setup();
  int zero[12] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11};
  fromTheirs(zero, 0);
  buildBall();
  if (ac > 2) {
    const bool solve = !strcmp(av[1], "solve");
    NEED((solve && ac == 4) || (!strcmp(av[1], "check") && ac == 3), "arguments");
    FILE *in = fopen(av[2], "r"), *out = solve ? fopen(av[3], "w") : nullptr;
    NEED(in && (out || !solve), "files");
    char line[4096];
    int n = 0, wrong = 0;
    map<int, int> h;
    while (fgets(line, sizeof line, in)) {
      const char* p = line;
      bool ok = true;
      St s = readState(p, ok);
      if (!ok) continue;
      char* e;
      const int claimed = strtol(p, &e, 10);
      Result r = distance(s, 6);
      n++;
      h[r.solved ? r.dist : 15]++;
      if (e != p) {
        const bool good = claimed < 0 ? !r.solved || r.dist > -claimed : r.solved && (claimed < 100 ? r.dist == claimed : r.dist <= claimed - 100);
        wrong += !good;
        if (!good) printf("DIFFERENT: %s claimed %d, found %s%d\n", theirs(s).c_str(), claimed, r.solved ? "" : "at least ", r.dist);
      }
      if (solve) fprintf(out, "%d %s\n", r.solved ? r.dist : -1, ids(r.sol).c_str());
    }
    if (out) fclose(out);
    printf("%d states:", n);
    for (auto& x : h) printf(" %s%d(x%d)", x.first == 15 ? ">=" : "", x.first, x.second);
    printf(";  claims that are wrong: %d  [%.0f s, %.2f GB]\n", wrong, secs(), peak / 1e9);
    return wrong != 0;
  }
  selfTest();
  // the five classes that are at distance 15 with the 29 moves, and their images under the F/B block half turns
  static const int LIST[5][13] = {{1, 2, 0, 8, 3, 9, 11, 10, 5, 6, 4, 7, 680},
                                  {1, 2, 0, 8, 3, 9, 11, 10, 5, 6, 4, 7, 686},
                                  {1, 2, 5, 7, 10, 4, 8, 11, 0, 6, 9, 3, 47713},
                                  {2, 9, 11, 0, 6, 3, 7, 8, 5, 10, 1, 4, 47713},
                                  {2, 9, 11, 0, 6, 3, 7, 8, 5, 10, 1, 4, 47735}};
  u64 total = 0;
  bool all = true;
  for (int c = 0; c < 5; c++) {
    St s = fromTheirs(LIST[c], LIST[c][12]);
    int st;
    classKey(s, &st);
    total += 64 / st;
    Result r = distance(s, 6);
    all &= r.solved;
    printf("old deepest class %d (%d states): distance %s%d  %s\n   F/B half turns lead to distance", c + 1, 64 / st, r.solved ? "" : "at least ",
           r.dist, text(r.sol).c_str());
    for (auto& m : MV)
      if (m.id < NBM && BMV[m.id].ax == 2) {
        Result q = distance(turned(m, s), 6);
        printf("  %s %d", nameOf(m.id).c_str(), q.dist);
        all &= q.solved;
      }
    printf("  [%.0f s]\n", secs());
  }
  NEED(total == 224, "%llu states", total);
  printf("%s  [%.0f s, peak %.2f GB]\n",
         all ? "RESULT: all 224 states that need 15 with 29 moves need at most 14 with the compounds" : "RESULT: some state still needs more than 14",
         secs(), peak / 1e9);
}
