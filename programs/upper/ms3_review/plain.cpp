// plain.cpp -- distances on the sticker cube, without symmetries and without model.h
//
//   plain bfs <metric> <depth> [33]            breadth-first search from the solved cubes with all 29 (33) turns at their real costs
//   plain dist <metric> <b> <f> <file> [33]    exact distances of the states in the file, up to b + f:
//        all states within b of the goal are stored; from the state every sequence of f turns (cost 1 each) is tried.
//        If the distance is <= b + f, some position on a shortest path is f' <= f turns from the state and exactly within b of the goal.
//   State files: one state per line, "S <name> <expected> | x y z > x y z  (12 pairs of wing places) | place colours (24 letters) | parity"
#include <arm_neon.h>
#include <atomic>
#include <chrono>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mach/mach.h>
#include <mutex>
#include <random>
#include <sstream>
#include <sys/mman.h>
#include <thread>
#include "sticker.h"
using namespace std;
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
static int NT = getenv("THREADS") ? atoi(getenv("THREADS")) : 10;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static double footGB() {
  task_vm_info_data_t i;
  mach_msg_type_number_t c = TASK_VM_INFO_COUNT;
  task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&i, &c);
  return i.phys_footprint / 1e9;
}
// compact state: partner slots, colours of the 24 centre places (8 per axis), parity.  Slots are numbered by the sticker model itself.
struct Fs {
  alignas(16) u8 m[16];
  u32 cen;
  u32 par;
};
static vector<stk::Cubie> SA, SB;  // slots of the two orbits, same edge = same number
static vector<int> CP;             // centre places, x axis first, then y, z
struct FMove {
  alignas(16) u8 H[16], Li[16];
  u32 tab[3][256];
  u32 par;
  int cost, ax;
  string name;
};
static vector<FMove> MV;
static void setup(int metric, bool comp) {
  for (auto& c : stk::orbitA()) SA.push_back(c), SB.push_back(stk::mate(c));
  for (int ax = 0; ax < 3; ax++)
    for (auto& q : stk::G.cub)
      if (q.second.size() == 1 && stk::G.P[q.second[0]].ax == ax) CP.push_back(q.second[0]);
  SCHECK(SA.size() == 12 && CP.size() == 24, "slots");
  auto T = stk::turnsH2();
  if (comp)
    for (auto& t : stk::compounds()) T.push_back(t);
  for (auto& t : T) {
    FMove f;
    memset(&f, 0, offsetof(FMove, cost));
    f.name = t.name;
    f.ax = t.ax;
    f.cost = t.cost(metric);
    if (t.name.find('\'') != string::npos) f.cost = 1;
    for (int i = 0; i < 16; i++) f.H[i] = f.Li[i] = i;
    vector<int> lo;
    for (int k = 0; k < 12; k++) {
      auto a = stk::cubieAt(t.q[stk::G.cub.at(SA[k])[0]]), b = stk::cubieAt(t.q[stk::G.cub.at(SB[k])[0]]);
      int ia = find(SA.begin(), SA.end(), a) - SA.begin(), ib = find(SB.begin(), SB.end(), b) - SB.begin();
      SCHECK(ia < 12 && ib < 12, "a turn mixes the wing orbits");
      f.Li[ia] = k;
      f.H[k] = ib;
      lo.push_back(ia);
    }
    vector<stk::Cubie> cor, cor0;
    for (auto& q : stk::G.cub)
      if (stk::isCorner(q.first)) cor0.push_back(q.first), cor.push_back(stk::cubieAt(t.q[q.second[0]]));
    f.par = stk::sgn(lo) ^ stk::sgn(cor) ^ stk::sgn(cor0);
    for (int ax = 0; ax < 3; ax++)
      for (int x = 0; x < 256; x++)
        for (int i = 0; i < 8; i++)
          if (x >> i & 1) {
            int j = find(CP.begin(), CP.end(), t.q[CP[ax * 8 + i]]) - CP.begin();
            SCHECK(j < 24, "centre");
            f.tab[ax][x] |= 1u << j;
          }
    MV.push_back(f);
  }
}
static inline Fs go(const Fs& s, const FMove& f) {
  Fs r;
  vst1q_u8(r.m, vqtbl1q_u8(vld1q_u8(f.H), vqtbl1q_u8(vld1q_u8(s.m), vld1q_u8(f.Li))));
  r.cen = f.tab[0][s.cen & 255] | f.tab[1][s.cen >> 8 & 255] | f.tab[2][s.cen >> 16];
  r.par = s.par ^ f.par;
  return r;
}
static Fs pack(const stk::Seen& a) {
  Fs s;
  memset(&s, 0, sizeof s);
  for (int i = 0; i < 16; i++) s.m[i] = i;
  for (int k = 0; k < 12; k++) s.m[k] = find(SB.begin(), SB.end(), a.partner.at(SA[k])) - SB.begin();
  for (int i = 0; i < 24; i++)
    if (a.centre.at(CP[i])) s.cen |= 1u << i;
  s.par = a.parity;
  return s;
}
// exact 62-bit key: ten partner numbers (the last two follow from evenness), seven colours per axis (each has four of each colour), parity
static inline u64 keyOf(const Fs& s) {
  uint16x8_t w = vreinterpretq_u16_u8(vld1q_u8(s.m));
  w = vsraq_n_u16(w, w, 4);
  u64 k = vget_lane_u64(vreinterpret_u64_u8(vmovn_u16(w)), 0) & ((1ull << 40) - 1);
  return k | (u64)(s.cen & 127) << 40 | (u64)(s.cen >> 8 & 127) << 47 | (u64)(s.cen >> 16 & 127) << 54 | (u64)s.par << 61;
}
static Fs fromKey(u64 k) {
  Fs s;
  memset(&s, 0, sizeof s);
  for (int i = 0; i < 16; i++) s.m[i] = i;
  int used = 0, inv = 0;
  for (int i = 0; i < 10; i++) used |= 1 << (s.m[i] = k >> (4 * i) & 15);
  int a = __builtin_ctz(4095 & ~used), b = __builtin_ctz(4095 & ~used & ~(1 << a));
  s.m[10] = a;
  s.m[11] = b;
  for (int i = 0; i < 12; i++)
    for (int j = 0; j < i; j++) inv ^= s.m[j] > s.m[i];
  if (inv) swap(s.m[10], s.m[11]);
  for (int ax = 0; ax < 3; ax++) {
    u32 c = k >> (40 + 7 * ax) & 127;
    if (__builtin_popcount(c) == 3) c |= 128;
    s.cen |= c << (8 * ax);
  }
  s.par = k >> 61;
  return s;
}
struct Table {  // open addressing, entries key + 1
  u64* t = nullptr;
  int lg = 0;
  void init(int l) {
    lg = l;
    t = (u64*)mmap(nullptr, 8ull << lg, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    if (t == MAP_FAILED) exit(1);
  }
  inline u64 slot(u64 k) const { return (k * 0x9E3779B97F4A7C15ull) >> (64 - lg); }
  bool insert(u64 k) {
    u64 i = slot(k), v = k + 1;
    for (;; i = (i + 1) & ((1ull << lg) - 1)) {
      u64 c = __atomic_load_n(t + i, __ATOMIC_RELAXED);
      if (c == v) return false;
      if (!c) {
        u64 z = 0;
        if (__atomic_compare_exchange_n(t + i, &z, v, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return true;
        if (z == v) return false;
      }
    }
  }
  inline bool has(u64 k) const {
    for (u64 i = slot(k);; i = (i + 1) & ((1ull << lg) - 1)) {
      if (t[i] == k + 1) return true;
      if (!t[i]) return false;
    }
  }
};
static void par(size_t n, size_t grain, function<void(int, size_t, size_t)> f) {
  atomic<size_t> nx(0);
  vector<thread> th;
  for (int t = 0; t < NT; t++)
    th.emplace_back([&, t] {
      for (size_t a; (a = nx.fetch_add(grain)) < n;) f(t, a, min(n, a + grain));
    });
  for (auto& x : th) x.join();
}
static vector<u64> goalKeys() {  // the solved cube in its four centre frames, found by the physical test
  vector<u64> g;
  stk::Seen s = stk::look(stk::Cube());
  for (int w = 0; w < 8; w++) {
    stk::Seen t = s;
    for (auto& q : t.centre)
      if (w >> stk::G.P[q.first].ax & 1) q.second = 3 - q.second;
    if (stk::finished(t)) g.push_back(keyOf(pack(t)));
  }
  SCHECK(g.size() == 4, "4 goals");
  return g;
}
static vector<vector<u64>> bfs(Table& T, int depth, bool heavy, bool print, bool keepLast) {
  vector<vector<u64>> L(depth + 1);
  for (u64 g : goalKeys())
    if (T.insert(g)) L[0].push_back(g);
  double t0 = now();
  int top = 1;
  for (auto& m : MV) top = max(top, m.cost);
  if (print) printf("layer 0 %zu\n", L[0].size());
  for (int d = 1; d <= depth; d++) {
    vector<vector<u64>> out(NT);
    atomic<u64> cnt(0);
    bool store = d < depth || keepLast;
    for (int c = 1; c <= (heavy ? top : 1) && c <= d; c++) {  // cheap moves first or last: the layer d is the set of new states reached at cost d
      auto& src = L[d - c];
      par(src.size(), 2048, [&](int t, size_t a, size_t b) {
        u64 n = 0;
        for (size_t i = a; i < b; i++) {
          Fs s = fromKey(src[i]);
          for (auto& m : MV)
            if (m.cost == c) {
              u64 k = keyOf(go(s, m));
              if (T.insert(k)) {
                n++;
                if (store) out[t].push_back(k);
              }
            }
        }
        cnt += n;
      });
    }
    for (auto& v : out) {
      L[d].insert(L[d].end(), v.begin(), v.end());
      vector<u64>().swap(v);
    }
    if (print) printf("layer %d %llu  (%.1f s, %.2f GB)\n", d, (u64)cnt, now() - t0, footGB());
    fflush(stdout);
  }
  return L;
}
int main(int ac, char** av) {
  string mode = ac > 1 ? av[1] : "";
  if (mode == "bfs" && ac >= 4) {
    int met = atoi(av[2]), depth = atoi(av[3]);
    setup(met, ac > 4);
    // the compact moves against the real stickers
    mt19937_64 rng(5);
    auto T = stk::turnsH2();
    if (ac > 4)
      for (auto& t : stk::compounds()) T.push_back(t);
    size_t n = 0;
    for (int w = 0; w < 40; w++) {
      stk::Cube c;
      Fs s = pack(stk::look(c));
      for (int i = 0; i < 60; i++) {
        int j = rng() % T.size();
        c.turn(T[j].q);
        s = go(s, MV[j]);
        Fs r = pack(stk::look(c)), z = fromKey(keyOf(s));
        SCHECK(!memcmp(r.m, s.m, 16) && r.cen == s.cen && r.par == s.par, "compact move differs from the sticker turn");
        SCHECK(!memcmp(z.m, s.m, 16) && z.cen == s.cen && z.par == s.par, "key does not come back");
        n++;
      }
    }
    printf("compact moves equal the sticker turns on %zu steps of random walks\n", n);
    for (int heavy = 1; heavy >= 0; heavy--) {
      printf("metric %d, %zu turns, %s\n", met, MV.size(), heavy ? "all turns at their costs" : "only the turns of cost 1");
      Table H;
      H.init(depth >= 8 && met < 2 ? 28 : 27);
      auto L = bfs(H, depth, heavy, true, false);
      munmap(H.t, 8ull << H.lg);
      bool any = false;
      for (auto& m : MV) any |= m.cost > 1;
      if (!any) break;
    }
    return 0;
  }
  if (mode == "dist" && ac >= 6) {
    int met = atoi(av[2]), B = atoi(av[3]), F = atoi(av[4]);
    setup(met, ac > 6);
    vector<FMove> U;
    for (auto& m : MV)
      if (m.cost == 1) U.push_back(m);
    MV = U;
    int nm = MV.size();
    Table H;
    int lg = atoi(getenv("LG") ? getenv("LG") : "27");
    H.init(lg);
    double t0 = now();
    // BALL29=1 (33 turns only): the stored ball uses the 29 turns of H2, the forward part all 33.  A hit then proves "distance <= b + f'",
    // and a miss proves nothing.  Used to find solutions with a smaller table.
    bool b29 = getenv("BALL29") && ac > 6;
    vector<FMove> every = MV;
    if (b29) MV.resize(29);
    auto L = bfs(H, B, false, false, false);
    MV = every;
    if (b29) printf("the ball uses the 29 turns only: every distance below is an upper bound, and a miss proves nothing\n");
    // exact distances to the goal in the quotient (centres, parity): a lower bound used to cut
    vector<u8> cd(1u << 25, 255);
    {
      vector<u32> q;
      for (u64 g : goalKeys()) {
        Fs s = fromKey(g);
        u32 c = s.cen | s.par << 24;
        if (cd[c] == 255) cd[c] = 0, q.push_back(c);
      }
      for (size_t i = 0; i < q.size(); i++) {
        Fs s = fromKey(0);
        s.cen = q[i] & 0xffffff;
        s.par = q[i] >> 24;
        for (auto& m : MV) {
          Fs r = go(s, m);
          u32 c = r.cen | r.par << 24;
          if (cd[c] == 255) cd[c] = cd[q[i]] + 1, q.push_back(c);
        }
      }
      printf("ball of radius %d ready, quotient of %zu centre states has depth %d  (%.1f s, %.2f GB)\n", B, q.size(), cd[q.back()], now() - t0, footGB());
    }
    fflush(stdout);
    struct Job {
      string name, expect;
      Fs s;
      atomic<int> best;
      atomic<u64> leaves;
    };
    vector<unique_ptr<Job>> J;
    ifstream in(av[5]);
    string line;
    while (getline(in, line)) {
      if (line.empty() || line[0] != 'S') continue;
      istringstream is(line);
      string w, name, exp, bar;
      is >> w >> name >> exp >> bar;
      stk::Seen a;
      for (int i = 0; i < 12; i++) {
        stk::Cubie p, q;
        char gt;
        is >> p[0] >> p[1] >> p[2] >> gt >> q[0] >> q[1] >> q[2];
        SCHECK(is && gt == '>', "state line");
        a.partner[p] = q;
        a.partner[q] = p;
      }
      is >> bar;
      for (int i = 0; i < 24; i++) {
        int x, y, z;
        char col;
        is >> x >> y >> z >> col;
        auto& pl = stk::G.cub.at({x, y, z});
        SCHECK(is && pl.size() == 1, "centre place");
        int ax = stk::G.P[pl[0]].ax;
        const char* names[3] = {"LR", "DU", "BF"};
        SCHECK(col == names[ax][0] || col == names[ax][1], "colour on a wrong axis");
        a.centre[pl[0]] = col == names[ax][1] ? 3 : 0;
      }
      is >> bar >> a.parity;
      SCHECK((bool)is, "state line");
      stk::Cube c = stk::build(a);  // a real cube
      J.push_back(make_unique<Job>());
      J.back()->name = name;
      J.back()->expect = exp;
      J.back()->s = pack(stk::look(c));
      if (getenv("TURN")) J.back()->s = go(J.back()->s, MV.at(atoi(getenv("TURN"))));  // TURN=i: the state after one turn; its distance + 1 bounds that of the state
      J.back()->best = 99;
      J.back()->leaves = 0;
    }
    printf("%zu states read and built as sticker cubes\n", J.size());
    // iterative deepening over the number of turns f' = 0..F before the stored ball is reached; complete for every f'
    for (int f = 0; f <= F; f++) {
      // split the work after two turns
      struct W {
        int j, a, b;
      };
      vector<W> w;
      for (size_t j = 0; j < J.size(); j++) {
        if (J[j]->best < 99) continue;
        if (f < 3) w.push_back({(int)j, -1, -1});
        else
          for (int a = 0; a < nm; a++)
            for (int b = 0; b < nm; b++)
              if (!(MV[b].ax == MV[a].ax && b <= a)) w.push_back({(int)j, a, b});
      }
      par(w.size(), 1, [&](int, size_t a, size_t e) {
        for (size_t i = a; i < e; i++) {
          Job& job = *J[w[i].j];
          u64 leaves = 0;
          const int Q = 64;
          u64 ring[Q];
          int rn = 0;
          bool hit = false;
          auto drain = [&] {
            for (int x = 0; x < rn; x++) hit |= H.has(ring[x]);
            rn = 0;
          };
          // turns of one axis commute: only increasing numbers inside a run on one axis
          function<void(const Fs&, int, int)> rec = [&](const Fs& s, int left, int last) {
            if (cd[s.cen | s.par << 24] > B + left) return;
            if (!left) {
              u64 k = keyOf(s);
              __builtin_prefetch(H.t + H.slot(k));
              ring[rn++] = k;
              leaves++;
              if (rn == Q) drain();
              return;
            }
            for (int m = 0; m < nm; m++)
              if (last < 0 || MV[m].ax != MV[last].ax || m > last) rec(go(s, MV[m]), left - 1, m);
          };
          if (w[i].a < 0) rec(job.s, f, -1);
          else rec(go(go(job.s, MV[w[i].a]), MV[w[i].b]), f - 2, w[i].b);
          drain();
          job.leaves += leaves;
          if (hit) {
            int d = f;
            int cur = job.best;
            while (d < cur && !job.best.compare_exchange_weak(cur, d)) {
            }
          }
        }
      });
    }
    // a first hit after f' > 0 turns lies exactly on the rim of the ball; for f' = 0 look at the layers
    int ok = 0, bad = 0, beyond = 0;
    for (auto& j : J) {
      string d;
      if (j->best == 99) d = b29 ? "nothing" : ">" + to_string(B + F);
      else if (j->best > 0) d = (b29 ? "<=" : "") + to_string(B + j->best);
      else {
        Table T2;
        T2.init(lg);
        for (int b = 0; b <= B; b++) {
          Table T3;
          T3.init(lg);
          bfs(T3, b, false, false, false);
          bool h = T3.has(keyOf(j->s));
          munmap(T3.t, 8ull << lg);
          if (h) {
            d = to_string(b);
            break;
          }
        }
        munmap(T2.t, 8ull << lg);
      }
      // the expectation is "n", "<=n" or ">n"
      const string& e = j->expect;
      int v = j->best == 99 ? B + F + 1 : atoi(d.c_str() + (d[0] == '<' ? 2 : 0));
      bool good = e[0] == '>' ? v > atoi(e.c_str() + 1) : e.substr(0, 2) == "<=" ? v <= atoi(e.c_str() + 2) : v == atoi(e.c_str()) || (j->best == 99 && atoi(e.c_str()) > B + F);
      if (b29) good = j->best < 99 && e.substr(0, 2) == "<=" && v <= atoi(e.c_str() + 2);
      good ? ok++ : bad++;
      beyond += j->best == 99 && !b29;
      printf("%s expected %s found %s  (%llu sequences tried) %s\n", j->name.c_str(), e.c_str(), d.c_str(), (u64)j->leaves, good ? "ok" : "WRONG");
    }
    printf("%d states: %d as expected, %d not; %d of them proved to be farther than %d  (%.1f s, %.2f GB)\n", ok + bad, ok, bad, beyond, B + F, now() - t0, footGB());
    return bad ? 1 : 0;
  }
  printf("usage: see the head of plain.cpp\n");
  return 1;
}
