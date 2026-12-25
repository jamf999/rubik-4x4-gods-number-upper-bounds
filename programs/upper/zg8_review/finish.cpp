// finish.cpp -- follow-up to the review: takes positions that solve.cpp brought to the start of merged stage 3 on to a solved cube.
//   finish test cube | layers | random   tests: the 3x3x3 solver (cube3.h); the stage 3 model and search near the goals (finish3.h); the search on random states
//   finish run IN OUT NODES3 NODES33 IN = lines of solve.cpp.  OUT = the same lines with three more fields:
//                                      stage 3 moves | outer turns of the 3x3x3 | stage 3 length, 3x3x3 length, nodes of both searches
//                                      A stage 3 that is not finished within NODES3 nodes is written as "unsolved: more than K moves" and counted.
// The colours follow replay.py: F 0, B 1, R 2, L 3, U 4, D 5.  finish_replay.py checks OUT on its own stickers and shares no code with this file.
#include "cube3.h"
#include "finish3.h"
using namespace zr;
typedef std::array<u8, 96> Stick;
static int faceColour(const V3& n) { return n[2] ? (n[2] > 0 ? 0 : 1) : n[0] ? (n[0] > 0 ? 2 : 3) : (n[1] > 0 ? 4 : 5); }
static Stick play(const Stick& c, const Stick& s) {
  Stick r;
  for (int i = 0; i < 96; i++) r[s[i]] = c[i];
  return r;
}
static Stick SOLVED;
static vector<int> WST[24], KST[8];    // stickers of a wing place, of a corner place
static std::map<string, int> NAME;     // move name -> number in MV
static std::map<std::array<int, 3>, int> WHO;  // place, two colours -> wing
static int FITS[24][24];               // the one rotation that takes wing place h to p
static void setup() {
  buildGeometry();
  for (int i = 0; i < 96; i++) {
    SOLVED[i] = faceColour(STK[i].n);
    for (int k = 0; k < 24; k++)
      if (STK[i].p == WING[k]) WST[k].push_back(i);
    for (int k = 0; k < 8; k++)
      if (STK[i].p == CORN[k]) KST[k].push_back(i);
  }
  for (size_t m = 0; m < MV.size(); m++) REQ(NAME.insert({moveName(MV[m]), m}).second, "two moves with one name");
  memset(FITS, 255, sizeof FITS);
  for (int g = 0; g < 48; g++) {
    if (SYMS[g].det != 1) continue;
    const Stick t = play(SOLVED, SYMS[g].s);
    for (int h = 0; h < 24; h++) {
      const int p = SYMS[g].w[h];
      REQ(FITS[h][p] < 0, "two rotations take a wing to one place");
      FITS[h][p] = g;
      REQ(WHO.insert({{p, t[WST[p][0]], t[WST[p][1]]}, h}).second, "two wings look the same");
    }
  }
  REQ(WHO.size() == 576, "wings and places");
}
static bool uniform(const Stick& c) {  // every face in one colour
  std::map<V3, int> f;
  for (int i = 0; i < 96; i++)
    if (!f.insert({STK[i].n, c[i]}).second && f[STK[i].n] != c[i]) return false;
  return true;
}
struct State {
  uint8x16_t P;
  int u, r, f, b, type;  // type: 0 = pair 2/3 on R/L (home), 1 = on U/D
  int centre() const { return Stage3::cIdx(u, r, f, b); }
};
static State readState(const Stage3& S, const Stick& c) {
  State s;
  u8 at[24], where[24], P[16], e[12], k[8];
  memset(P, 255, 16);
  for (int p = 0; p < 24; p++) {
    auto it = WHO.find({p, c[WST[p][0]], c[WST[p][1]]});
    REQ(it != WHO.end(), "no such wing");
    at[p] = it->second, where[it->second] = p;
  }
  for (int l = 0; l < 12; l++) {
    const int q = where[(at[l] + 12) % 24];
    REQ(q >= 12, "both wings of an edge on LOW");
    P[l] = q - 12, e[at[l] % 12] = l;
  }
  REQ(permParity(P, 12) == 0, "odd pairing at the start of stage 3");
  s.P = vld1q_u8(P);
  auto half = [&](int base, int colour) {
    int m = 0;
    for (int i = 0; i < 8; i++) {
      const int x = c[CEN[base + i]];
      REQ(x / 2 == colour / 2, "a foreign centre on an axis");
      m |= (x == colour) << i;
    }
    return m;
  };
  s.type = c[CEN[8]] / 2 == 1 ? 0 : 1;
  s.f = S.r12[half(0, 0)], s.r = S.r4[half(8, s.type ? 4 : 2)], s.u = S.r4[half(16, s.type ? 2 : 4)];
  REQ(s.f < 12 && s.r < 70 && s.u < 70, "centre patterns");
  for (int p = 0; p < 8; p++) {  // corner in place p: its three colours are those of its home place
    std::multiset<int> x;
    for (int i : KST[p]) x.insert(c[i]);
    int who = -1;
    for (int h = 0; h < 8; h++) {
      std::multiset<int> y;
      for (int i : KST[h]) y.insert(SOLVED[i]);
      if (x == y) who = h;
    }
    REQ(who >= 0, "no such corner");
    k[who] = p;
  }
  s.b = permParity(e, 12) ^ permParity(k, 8);
  return s;
}
// the solved cube in all positions that have pair 0/1 on F/B: the goals of stage 3, by type
static vector<int> goalsOf(const Stage3& S, int type) {
  vector<int> g;
  for (auto& y : SYMS) {
    if (y.det != 1 || SYC[&y - &SYMS[0]](ZS) != ZS) continue;
    const State s = readState(S, play(SOLVED, y.s));
    REQ(rankP(s.P) == 0, "a turned solved cube has unpaired wings");
    if (s.type == type) g.push_back(s.centre());
  }
  std::sort(g.begin(), g.end());
  REQ(g.size() == 4 && std::unique(g.begin(), g.end()) == g.end(), "4 goals");
  return g;
}
static int faceAt(const Stick& c, const V3& n) {
  for (int i : CEN)
    if (STK[i].n == n) return c[i];
  fail("face");
}
// the 3x3x3 in a cube with uniform faces and paired wings; its solved state is the one the centres show
static Cube3::St read3(const Cube3& K, const Stick& c) {
  V3 home[6];
  for (int ax = 0; ax < 3; ax++)
    for (int s : {-1, 1}) home[faceAt(c, Cube3::unit(ax, s))] = Cube3::unit(ax, s);
  Cube3::Stickers w;
  auto piece = [&](const V3& p3, const V3& p4) {  // the cubie in place p3 of the 3x3x3, read off the cubie p4 of the 4x4x4
    V3 h{};
    vector<std::pair<V3, V3>> v;
    for (int i = 0; i < 96; i++)
      if (STK[i].p == p4) {
        const V3 n = home[c[i]];
        for (int a = 0; a < 3; a++) h[a] += n[a];
        v.push_back({n, STK[i].n});
      }
    for (auto& x : v) {
      const auto key = std::make_pair(h, x.first), val = std::make_pair(p3, x.second);
      if (!w.insert({key, val}).second) REQ(w[key] == val, "the two wings of an edge differ");
    }
  };
  for (auto& p : K.cor) piece(p, {3 * p[0], 3 * p[1], 3 * p[2]});
  for (auto& p : K.edg)
    for (int s : {-1, 1}) piece(p, {p[0] ? 3 * p[0] : s, p[1] ? 3 * p[1] : s, p[2] ? 3 * p[2] : s});
  REQ(w.size() == 48, "stickers of the 3x3x3: %zu", w.size());
  return K.fromStickers(w);
}
static vector<string> split(const string& s, char d) {
  vector<string> r(1);
  for (char c : s)
    if (c == d) r.emplace_back();
    else r.back() += c;
  return r;
}
static vector<string> words(const string& s) {
  vector<string> r;
  if (s == "-") return r;
  for (auto& w : split(s, ' '))
    if (!w.empty()) r.push_back(w);
  return r;
}
static Stick rebuild(const string& line) {  // the position after stage 2
  const auto f = split(line, '|');
  REQ(f.size() == 8, "a line has 8 fields");
  Stick c = SOLVED;
  if (f[1] != "-") {
    for (auto& w : words(f[1])) c = play(c, MV[NAME.at(w)].s);
  } else {
    const auto col = words(f[2]), pos = words(f[3]);
    REQ(col.size() == 24 && pos.size() == 24, "colours and places");
    for (int i = 0; i < 24; i++) c[CEN[i]] = stoi(col[i]);
    for (int h = 0; h < 24; h++) {
      const Sym& y = SYMS[FITS[h][stoi(pos[h])]];
      for (int j : WST[h]) c[y.s[j]] = SOLVED[j];
    }
  }
  for (auto& w : words(f[4])) c = play(c, MV[NAME.at(w)].s);
  if (f[5] != "-") {
    const int ax = f[5][0] - 'X', t = f[5][1] == '+' ? 1 : 3;
    Stick r;
    for (int j = 0; j < 96; j++) r[j] = stkIdx(quarter(STK[j].p, ax, t), quarter(STK[j].n, ax, t));
    c = play(c, r);
  }
  for (auto& w : words(f[6])) c = play(c, MV[NAME.at(w)].s);
  return c;
}
static string text(const vector<int>& mv) {
  string s;
  for (int m : mv) s += (s.empty() ? "" : " ") + moveName(MV[m]);
  return s.empty() ? "-" : s;
}
static vector<int> movesOf(const Stage3::Search& Q) {
  vector<int> r;
  for (auto* s : Q.path) r.insert(r.end(), s->mv, s->mv + s->cost);
  return r;
}
//---------------------------------------------------------------------------------------------- tests
static void testLayers(Stage3& S) {
  std::mt19937_64 rng(1);
  for (int i = 0; i < 2000000; i++) {  // numbers of the pairings
    const u32 a = rng() % NP;
    const uint8x16_t P = unrankP(a);
    alignas(16) u8 p[16];
    vst1q_u8(p, P);
    REQ(rankP(P) == a, "rank");
    if (i < 20000) {
      u32 set = 0;
      for (int j = 0; j < 12; j++) set |= 1u << p[j];
      REQ(set == 0xfff && permParity(p, 12) == 0, "pairing %u", a);
    }
  }
  // the model follows the stickers, move by move
  long seen[2] = {0, 0};
  for (int k = 0; k < 400; k++) {
    Stick c = SOLVED;
    if (k & 1)
      for (auto& y : SYMS)
        if (y.det == 1 && y.m[2][2] == 1 && y.m[0][1] == -1) c = play(SOLVED, y.s);  // a quarter turn about z gives the other type
    State s = readState(S, c);
    for (int i = 0; i < 60; i++) {
      const Step& m = i % 3 ? S.single[rng() % 33] : [&]() -> const Step& { auto& v = S.step[rng() % 3]; return v[rng() % v.size()]; }();
      for (int j = 0; j < m.cost; j++) c = play(c, MV[m.mv[j]].s);
      const State t = readState(S, c);
      const uint8x16_t P = Stage3::act(s.P, m);
      REQ(rankP(P) == rankP(t.P) && m.u[s.u] == t.u && m.r[s.r] == t.r && m.f[s.f] == t.f && (s.b ^ m.b) == t.b && s.type == t.type, "the model leaves the stickers");
      s = t, seen[s.type]++;
    }
  }
  printf("stage 3 model = stickers on %ld + %ld moves and steps (both types)\n", seen[0], seen[1]);
  S.getP(true);
  const auto g0 = goalsOf(S, 0), g1 = goalsOf(S, 1);
  // layers of the whole stage 3 space around the 4 goals, against the published ones (../btm_compound/README.md, 33 moves)
  static const u64 PUB[7] = {4, 12, 228, 2992, 41320, 582836, 8123724};
  for (int type = 0; type < 2; type++) {
    const auto& g = type ? g1 : g0;
    const auto C = S.buildC(g);
    vector<vector<u64>> L(1);
    for (int x : g) L[0].push_back(x);
    const int D = type ? 5 : 6;
    for (int d = 0; d < D; d++) {
      vector<vector<u64>> part(64);
      parFor(64, 1, [&](size_t t, int) {
        for (size_t i = t; i < L[d].size(); i += 64) {
          const u64 v = L[d][i];
          const int x = v % 117600, b = x & 1, f = x / 2 % 12, r = x / 24 % 70, u = x / 1680;
          const uint8x16_t P = unrankP(v / 117600);
          for (auto& s : S.single) part[t].push_back(rankP(Stage3::act(P, s)) * 117600ull + Stage3::cIdx(s.u[u], s.r[r], s.f[f], b ^ s.b));
        }
        std::sort(part[t].begin(), part[t].end());
        part[t].erase(std::unique(part[t].begin(), part[t].end()), part[t].end());
      });
      vector<u64> n;
      for (auto& p : part) n.insert(n.end(), p.begin(), p.end()), vector<u64>().swap(p);
      std::sort(n.begin(), n.end());
      n.erase(std::unique(n.begin(), n.end()), n.end());
      for (int back = 0; back < 2 && d - back >= 0; back++) {
        vector<u64> k;
        std::set_difference(n.begin(), n.end(), L[d - back].begin(), L[d - back].end(), std::back_inserter(k));
        n.swap(k);
      }
      L.push_back(n);
    }
    for (int d = 0; d <= D; d++) REQ(L[d].size() == PUB[d], "layer %d has %zu states, published %llu", d, L[d].size(), PUB[d]);
    // the search finds exactly these distances; the lower bound never exceeds them
    long n = 0;
    for (int d = 0; d <= D; d++)
      for (int i = 0; i < 300; i++) {
        const u64 v = L[d][rng() % L[d].size()];
        const int x = v % 117600;
        Stage3::Search Q(S, C);
        int reached;
        REQ(std::max<int>(S.distP(v / 117600), C[x]) <= d, "the lower bound is too high");
        REQ(Q.solve(unrankP(v / 117600), x / 1680, x / 24 % 70, x / 2 % 12, x & 1, 14, reached) == d && (int)movesOf(Q).size() == d, "the search misses the distance %d", d);
        n++;
      }
    printf("type %d: layers 0..%d around the 4 goals equal the published ones (last %llu); %ld states searched, all distances right\n", type, D, PUB[D], n);
  }
}
static void testRandom(Stage3& S) {  // random states of the whole space: shares of the lengths against the published ones
  std::mt19937_64 rng(4);
  S.getP(true);
  const auto C = S.buildC(goalsOf(S, 0));
  const int N = getenv("ZR_RANDOM") ? atoi(getenv("ZR_RANDOM")) : 300;  // logs/finish_test_random.log: 1000
  vector<std::array<u64, 2>> st(N);
  for (auto& s : st) s = {rng() % NP, rng() % 117600};
  vector<int> len(N);
  std::atomic<u64> nodes(0);
  const double t0 = secs();
  parFor(N, 1, [&](size_t i, int) {
    Stage3::Search Q(S, C);
    int reached;
    const int x = st[i][1];
    len[i] = Q.solve(unrankP(st[i][0]), x / 1680, x / 24 % 70, x / 2 % 12, x & 1, 14, reached);
    REQ(len[i] >= 0, "a stage 3 state above 14");
    nodes += Q.nodes;
  });
  const double ALL = 28165294080000.0, pub[4] = {ALL - 2549899099380.0 - 13887737605312.0 - 11417898740608.0 - 32090243456.0, 2549899099380.0, 13887737605312.0, 11417898740608.0 + 32090243456.0};
  double got[4] = {0, 0, 0, 0}, chi = 0;
  int most = 0;
  for (int l : len) got[l <= 10 ? 0 : l == 11 ? 1 : l == 12 ? 2 : 3]++, most = std::max(most, l);
  printf("%d random stage 3 states: longest %d; lengths <= 10, 11, 12, >= 13:", N, most);
  for (int i = 0; i < 4; i++) printf(" %.0f (expected %.1f)", got[i], N * pub[i] / ALL), chi += (got[i] - N * pub[i] / ALL) * (got[i] - N * pub[i] / ALL) / (N * pub[i] / ALL);
  printf("; chi square %.2f with 3 degrees of freedom; %.3g nodes, %.0f s\n", chi, (double)nodes, secs() - t0);
  REQ(chi < 16.3, "the shares do not fit (p < 0.001)");
}
static void testCube(const Cube3& K) {
  std::mt19937_64 rng(2);
  auto random = [&] {
    Cube3::St s = K.solved;
    std::shuffle(s.cp, s.cp + 8, rng), std::shuffle(s.ep, s.ep + 12, rng);
    if (permParity(s.cp, 8) != permParity(s.ep, 12)) std::swap(s.ep[0], s.ep[1]);
    int t = 0, f = 0;
    for (int i = 0; i < 7; i++) s.co[i] = rng() % 3, t += s.co[i];
    for (int i = 0; i < 11; i++) s.eo[i] = rng() % 2, f ^= s.eo[i];
    s.co[7] = (3 - t % 3) % 3, s.eo[11] = f;
    return s;
  };
  for (int i = 0; i < 2000; i++) {
    Cube3::St s = random();
    REQ(K.fromStickers(K.toStickers(s)) == s && Cube3::illegal(s).empty(), "stickers of the 3x3x3");
    Cube3::St t = s;
    t.co[3] = (t.co[3] + 1) % 3;
    REQ(Cube3::illegal(t) == "corner twist", "a twisted corner is not seen");
    t = s, t.eo[5] ^= 1;
    REQ(Cube3::illegal(t) == "edge flip", "a flipped edge is not seen");
    t = s, std::swap(t.ep[2], t.ep[9]);
    REQ(Cube3::illegal(t) == "parity", "wrong parity is not seen");
  }
  // the turns of the 3x3x3 are the outer turns of the 4x4x4: 200 random walks read off the stickers
  for (int k = 0; k < 200; k++) {
    Stick c = play(SOLVED, SYMS[FITS[0][rng() % 24]].s);
    Cube3::St s = K.solved;
    for (int i = 0; i < 30; i++) {
      const int m = rng() % 18;
      c = play(c, MV[blockId(K.tn[m].ax, K.tn[m].side < 0 ? 0 : 3, K.tn[m].side < 0 ? 0 : 3, K.tn[m].t)].s), s = K.apply(s, m);
      if (i % 10 == 9) REQ(read3(K, c) == s, "outer turns and the 3x3x3 differ");
    }
  }
  std::atomic<int> cnt[32];
  for (auto& x : cnt) x = 0;
  Cube3::St flip = K.solved;
  for (int i = 0; i < 12; i++) flip.eo[i] = 1;
  const int N = 40;
  vector<Cube3::St> v;
  for (int i = 0; i < N; i++) v.push_back(random());
  v.push_back(flip);
  std::atomic<u64> nodes(0);
  const double t0 = secs();
  parFor(v.size(), 1, [&](size_t i, int) {
    Cube3::Solver Q(K, 20);
    cnt[Q.solve(v[i], 2000000000ull).size()]++;
    nodes += Q.nodes;
  });
  printf("3x3x3: %d random states and the superflip solved; lengths:", N);
  for (int i = 0; i < 32; i++)
    if (cnt[i]) printf(" %d: %d", i, (int)cnt[i]);
  printf("  (%.3g nodes, %.0f s)\n", (double)nodes, secs() - t0);
}
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  REQ(ac >= 2, "usage: see the head of finish.cpp");
  capMemory(1.5);
  setup();
  const string mode = av[1];
  Stage3 S;
  const Cube3 K;
  if (mode == "test") {
    const string what = ac == 3 ? av[2] : "";
    REQ(what == "cube" || what == "layers" || what == "random", "test cube, test layers or test random");
    if (what == "cube") testCube(K);
    else if (what == "layers") testLayers(S);
    else testRandom(S);
    printf("TEST %s PASSED  (%.0f s, peak %.2f GB)\n", what.c_str(), secs(), peakBytes / 1e9);
    return 0;
  }
  REQ(mode == "run" && ac == 6, "usage: see the head of finish.cpp");
  vector<string> line;
  FILE* f = fopen(av[2], "r");
  REQ(f, "cannot read %s", av[2]);
  static char buf[8192];
  while (fgets(buf, sizeof buf, f)) {
    line.push_back(buf);
    while (!line.back().empty() && line.back().back() == '\n') line.back().pop_back();
  }
  fclose(f);
  const u64 n3 = strtoull(av[4], nullptr, 10), n33 = strtoull(av[5], nullptr, 10);
  S.getP(false);
  const vector<u8> C[2] = {S.buildC(goalsOf(S, 0)), S.buildC(goalsOf(S, 1))};
  printf("%zu positions; tables ready after %.0f s\n", line.size(), secs());
  vector<string> out(line.size());
  std::atomic<int> c3[16], c33[32], unsolved(0), done(0);
  for (auto& x : c3) x = 0;
  for (auto& x : c33) x = 0;
  std::mutex mu;
  double slow3 = 0, slow33 = 0;
  parFor(line.size(), 1, [&](size_t i, int) {
    Stick c = rebuild(line[i]);
    const State s = readState(S, c);
    Stage3::Search Q(S, C[s.type]);
    Q.limit = n3;
    int reached = 0;
    const double t0 = secs();
    const int d = Q.solve(s.P, s.u, s.r, s.f, s.b, 14, reached);
    const double t1 = secs();
    REQ(d != -1, "a stage 3 state above 14: %s", line[i].c_str());
    char b[200];
    if (d < 0) {
      unsolved++;
      snprintf(b, sizeof b, "|unsolved: more than %d moves|-|-1 -1 %llu 0", reached, Q.nodes);
      out[i] = line[i] + b;
      return;
    }
    const vector<int> m3 = movesOf(Q);
    REQ((int)m3.size() == d, "length of stage 3");
    for (int m : m3) c = play(c, MV[m].s);
    for (int k = 0; k < 24; k++) REQ(c[CEN[k]] == c[CEN[k / 4 * 4]], "a face is not in one colour after stage 3");
    const Cube3::St t = read3(K, c);
    const string why = Cube3::illegal(t);
    REQ(why.empty(), "not a legal 3x3x3 after stage 3: %s", why.c_str());
    Cube3::Solver R(K, 20);
    const vector<int> m33 = R.solve(t, n33);
    const double t2 = secs();
    vector<int> mm;
    for (int m : m33) {
      const int l = K.tn[m].side < 0 ? 0 : 3;
      mm.push_back(blockId(K.tn[m].ax, l, l, K.tn[m].t)), c = play(c, MV[mm.back()].s);
    }
    REQ(uniform(c), "the cube is not solved");
    snprintf(b, sizeof b, "|%d %zu %llu %llu", d, mm.size(), Q.nodes, R.nodes);
    out[i] = line[i] + "|" + text(m3) + "|" + text(mm) + b;
    c3[d]++, c33[mm.size()]++;
    std::lock_guard<std::mutex> g(mu);
    slow3 = std::max(slow3, t1 - t0), slow33 = std::max(slow33, t2 - t1);
    if (++done % 50 == 0) printf("  %d done, %.0f s\n", (int)done, secs());
  });
  f = fopen(av[3], "w");
  REQ(f, "cannot write %s", av[3]);
  for (auto& s : out) fprintf(f, "%s\n", s.c_str());
  REQ(!fclose(f), "write error");
  printf("stage 3 lengths:");
  for (int i = 0; i < 16; i++)
    if (c3[i]) printf(" %d: %d", i, (int)c3[i]);
  printf("\n3x3x3 lengths:");
  for (int i = 0; i < 32; i++)
    if (c33[i]) printf(" %d: %d", i, (int)c33[i]);
  printf("\nunsolved in stage 3: %d of %zu; slowest stage 3 search %.1f s, slowest 3x3x3 %.1f s; %.0f s in all, peak %.2f GB\n", (int)unsolved, line.size(), slow3, slow33, secs(), peakBytes / 1e9);
}
