// s2.cpp -- stage 2 with 47 moves: all states within 7 moves, and the start states within 8 and 9, from scratch.
//   s2 table DIR        writes DIR/start8.bin, DIR/start9.bin (0.83 GB each) and DIR/ball7.bin; compares the layers with ../merge12/logs
//   s2 spot DIR N SEED  N random start states: tables against a plain two-sided search that uses no symmetry and no rows
// A ball is stored by rows: for every row and every group (F class, p) the sorted list of C classes.  The next ball is found by pulling:
//   (row, column) is within d+1 iff some move leads into the ball of radius d.
#include <functional>
#include <random>
#include <unordered_map>
#include "s2model.h"
struct Ball {
  std::vector<u32> off;  // [row * 70 + f * 2 + p]
  std::vector<u16> c;
};
struct Pull {  // for move m, then symmetry g: where a column of the image comes from
  const S2Model& M;
  std::vector<u16> cInv;  // [(m * 16 + g) * NC + c']
  std::vector<u8> fFwd;   // [(m * 16 + g) * NF + f]
  std::vector<u32> to;    // [row * 47 + m] = cls of the moved representative
  explicit Pull(const S2Model& m_) : M(m_), cInv(47 * 16 * S2Model::NC), fFwd(47 * 16 * S2Model::NF), to(m_.rep.size() * 47) {
    par(47, 1, [&](size_t a, size_t b, int) {
      for (size_t m = a; m < b; m++)
        for (int g = 0; g < 16; g++) {
          const Perm h = then(M.mv[m], M.sy[g]), i = inverse(h);
          const SetMap ix(i.x), hx(h.x);
          for (int c = 0; c < M.NC; c++) cInv[(m * 16 + g) * M.NC + c] = M.cOf(ix(M.cRep[c]));
          for (int f = 0; f < M.NF; f++) fFwd[(m * 16 + g) * M.NF + f] = M.fOf(hx(M.fRep[f]));
        }
    });
    for (size_t r = 0; r < M.rep.size(); r++)
      for (int m = 0; m < 47; m++) to[r * 47 + m] = M.cls[M.mw[m](M.rep[r])];
  }
  // adds to bits the columns c of group (row, f, p) that move m takes into B
  void add(const Ball& B, size_t row, int m, int f, int p, u64* bits) const {
    const u32 k = to[row * 47 + m];
    const size_t h = m * 16 + (k & 15), g = (size_t)(k >> 4) * 70 + fFwd[h * M.NF + f] * 2 + (p ^ M.odd[m]);
    const u16* inv = &cInv[h * M.NC];
    for (u32 i = B.off[g]; i < B.off[g + 1]; i++) {
      const u32 c = inv[B.c[i]];
      bits[c >> 6] |= 1ull << (c & 63);
    }
  }
};
static const int W = (S2Model::NC + 63) / 64;
static Ball next(const S2Model& M, const Pull& P, const Ball& B) {
  Ball o;
  const size_t R = M.rep.size();
  o.off.assign(R * 70 + 1, 0);
  for (int pass = 0; pass < 2; pass++) {
    par(R, 64, [&](size_t a, size_t b, int) {
      u64 bits[W];
      for (size_t r = a; r < b; r++)
        for (int g = 0; g < 70; g++) {
          memset(bits, 0, sizeof bits);
          for (u32 i = B.off[r * 70 + g]; i < B.off[r * 70 + g + 1]; i++) bits[B.c[i] >> 6] |= 1ull << (B.c[i] & 63);
          for (int m = 0; m < 47; m++) P.add(B, r, m, g >> 1, g & 1, bits);
          if (!pass) {
            u32 n = 0;
            for (u64 x : bits) n += __builtin_popcountll(x);
            o.off[r * 70 + g + 1] = n;
          } else {
            u32 at = o.off[r * 70 + g];
            for (int w = 0; w < W; w++)
              for (u64 x = bits[w]; x; x &= x - 1) o.c[at++] = w * 64 + __builtin_ctzll(x);
            NEED(at == o.off[r * 70 + g + 1], "two passes differ");
          }
        }
    });
    if (!pass) {
      u64 n = 0;
      for (auto& x : o.off) {
        n += x;
        NEED(n < 1ull << 32, "ball too large");
        x = n;
      }
      NEED(memNow() + 2 * n < memCap, "no room");
      o.c.resize(n);
    }
  }
  return o;
}
static void count(const S2Model& M, const Ball& B, u64& all, u64& start) {
  all = start = 0;
  for (size_t r = 0; r < M.rep.size(); r++)
    for (int g = 0; g < 70; g++) {
      const u64 n = 4ull * M.orb[r] * (B.off[r * 70 + g + 1] - B.off[r * 70 + g]);
      all += n;
      if (M.is12[g >> 1] >= 0) start += n;
    }
}
static void flip64(u64* a) {  // transposes a 64 x 64 bit matrix: bit j of a[i] <-> bit i of a[j]
  for (int s = 32, i = 0; s; s >>= 1) {
    u64 m = ~0ull / ((1ull << s) + 1);
    if (s == 32) m = 0xFFFFFFFFull;
    for (i = 0; i < 64; i++)
      if (!(i & s)) {
        const u64 t = ((a[i] >> s) ^ a[i | s]) & m;
        a[i | s] ^= t;
        a[i] ^= t << s;
      }
  }
}
template<class F> static void fillStart(const S2Model& M, StartTable& T, F bitsOf) {  // bitsOf(row, f, p, bits)
  T.size(M);
  par(T.words, 1, [&](size_t a, size_t b, int) {
    std::vector<u64> x(64 * (W + 1));
    for (size_t w = a; w < b; w++)
      for (int g = 0; g < 12; g++) {
        std::fill(x.begin(), x.end(), 0);
        for (size_t j = 0; j < 64 && w * 64 + j < M.rep.size(); j++) bitsOf(w * 64 + j, M.f12[g >> 1], g & 1, &x[j * W]);
        for (int v = 0; v < W; v++) {
          u64 q[64];
          for (int j = 0; j < 64; j++) q[j] = x[j * W + v];
          flip64(q);
          for (int j = 0; j < 64 && v * 64 + j < M.NC; j++) T.d[(StartTable::col(g >> 1, g & 1, v * 64 + j)) * T.words + w] = q[j];
        }
      }
  });
}
int main(int ac, char** av) {
  guard(2.0, 6);
  NEED(ac >= 3, "usage: s2 table DIR | s2 spot DIR N SEED");
  const std::string dir = av[2], mode = av[1];
  const Geo G;
  const S2Model M(G);
  printf("stage 2: 47 moves, %zu rows, %d columns  [%.0f s, %.2f GB]\n", M.rep.size(), M.NC * 70, now(), memNow() / 1e9);
  if (mode == "table") {
    const Pull P(M);
    // from ../merge12/logs/m12_s2z_ext47_btm.log
    static const u64 LA[8] = {48, 288, 5904, 121216, 2451128, 53997944, 1181105664, 24112094272ull};
    static const u64 LS[10] = {48, 168, 3064, 63232, 1196408, 24567888, 503424240, 9503680384ull, 133807361928ull, 592652368808ull};
    Ball B;
    B.off.assign(M.rep.size() * 70 + 1, 0);
    {
      const u32 k = M.cls[G.LOW];
      NEED(M.cls[G.HIGH] >> 4 == k >> 4, "goal rows");
      // the representative of the goal row, with the images of the goal columns under every symmetry that takes LOW there
      std::set<std::pair<int, int>> goal;
      for (auto& g : M.sy) {
        const u32 s = Geo::img(g.w, G.LOW);
        if (s != M.rep[k >> 4] && s != (M.ALL ^ M.rep[k >> 4])) continue;
        for (u32 b : G.P12)
          for (u32 c : {G.UD, G.RL}) goal.insert({M.fOf(Geo::img(g.x, b)) * 2, M.cOf(Geo::img(g.x, c))});
      }
      for (auto& x : goal) {
        B.c.push_back(x.second);
        for (size_t i = (size_t)(k >> 4) * 70 + x.first + 1; i < B.off.size(); i++) B.off[i]++;
      }
    }
    u64 pa = 0, ps = 0;
    int wrong = 0;
    for (int d = 0;; d++) {
      u64 a, s;
      count(M, B, a, s);
      printf("depth %d: %15llu states, %15llu of them start states   %s  [%.0f s, %.2f GB]\n", d, a - pa, s - ps,
             a - pa == LA[d] && s - ps == LS[d] ? "= log" : "DIFFERS FROM THE LOG", now(), memNow() / 1e9);
      wrong += a - pa != LA[d] || s - ps != LS[d];
      pa = a;
      ps = s;
      if (d == 7) break;
      B = next(M, P, B);
    }
    {
      FILE* f = fopen((dir + "/ball7.bin").c_str(), "wb");
      NEED(f && fwrite(B.off.data(), 4, B.off.size(), f) == B.off.size() && fwrite(B.c.data(), 2, B.c.size(), f) == B.c.size() && !fclose(f), "write");
    }
    for (int d = 8; d < 10; d++) {
      StartTable T;
      fillStart(M, T, [&](size_t r, int f, int p, u64* bits) {
        if (d == 8) {
          for (u32 i = B.off[r * 70 + f * 2 + p]; i < B.off[r * 70 + f * 2 + p + 1]; i++) bits[B.c[i] >> 6] |= 1ull << (B.c[i] & 63);
          for (int m = 0; m < 47; m++) P.add(B, r, m, f, p, bits);
          return;
        }
        for (int m = 0; m < 47; m++) {  // two moves into the ball of radius 7
          const u32 k = P.to[r * 47 + m];
          const size_t h = m * 16 + (k & 15);
          const int f1 = P.fFwd[h * M.NF + f], p1 = p ^ M.odd[m];
          u64 b1[W] = {0};
          for (int n = 0; n < 47; n++) P.add(B, k >> 4, n, f1, p1, b1);
          const u16* inv = &P.cInv[h * M.NC];
          for (int w = 0; w < W; w++)
            for (u64 x = b1[w]; x; x &= x - 1) {
              const u32 c = inv[w * 64 + __builtin_ctzll(x)];
              bits[c >> 6] |= 1ull << (c & 63);
            }
        }
        for (u32 i = B.off[r * 70 + f * 2 + p]; i < B.off[r * 70 + f * 2 + p + 1]; i++) bits[B.c[i] >> 6] |= 1ull << (B.c[i] & 63);
        for (int m = 0; m < 47; m++) P.add(B, r, m, f, p, bits);
      });
      const u64 n = T.count(M);
      printf("depth %d: %15s         %15llu start states   %s   (%.6f%% within %d)  [%.0f s, %.2f GB]\n", d, "", n - ps,
             n - ps == LS[d] ? "= log" : "DIFFERS FROM THE LOG", 100.0 * n / (12.0 * 12870 * 2 * 2704156), d, now(), memNow() / 1e9);
      wrong += n - ps != LS[d];
      ps = n;
      T.save(dir + "/start" + std::to_string(d) + ".bin");
    }
    printf("RESULT: %s  [%.0f s, peak %.2f GB]\n", wrong ? "LAYERS DIFFER" : "every layer equals the log of the reviewed search", now(), memPeak / 1e9);
    return wrong != 0;
  }
  NEED(mode == "spot" && ac == 5, "mode");
  // a plain search: states are packed as they are, no symmetry, no classes
  StartTable T8, T9;
  T8.load(M, dir + "/start8.bin");
  const int N = atoi(av[3]);
  typedef u64 Key;
  auto pack = [](u32 S, u32 X, int p) { return (Key)S | (Key)(X & 0xFFFFFF) << 24 | (Key)p << 48; };  // X = C (16 bits) | F (8 bits)
  std::vector<SetMap> mx;
  for (auto& m : M.mv) mx.push_back(SetMap(m.x));
  const int LG = 24;
  std::vector<Key> h(1 << LG, ~0ull);
  std::vector<u8> dep(1 << LG);
  auto find = [&](Key k) {
    for (u64 s = k * 0x9E3779B97F4A7C15ull >> (64 - LG);; s = (s + 1) & ((1 << LG) - 1)) {
      if (h[s] == k) return (int)dep[s];
      if (h[s] == ~0ull) return 99;
    }
  };
  std::vector<Key> cur, nx;
  auto put = [&](Key k, int d) {
    u64 s = k * 0x9E3779B97F4A7C15ull >> (64 - LG);
    while (h[s] != ~0ull && h[s] != k) s = (s + 1) & ((1 << LG) - 1);
    if (h[s] == k) return;
    h[s] = k;
    dep[s] = d;
    nx.push_back(k);
  };
  for (u32 S : {G.LOW, G.HIGH})
    for (u32 C : {G.UD, G.RL})
      for (u32 F : G.P12) put(pack(S, C | F, 0), 0);
  printf("plain ball without symmetry:");
  for (int d = 0; d <= 4; d++) {
    printf(" %zu", nx.size());
    if (d == 4) break;
    cur.swap(nx);
    nx.clear();
    for (Key k : cur)
      for (int m = 0; m < 47; m++) put(pack(M.mw[m](k & 0xFFFFFF), mx[m](k >> 24 & 0xFFFFFF), (k >> 48 & 1) ^ M.odd[m]), d + 1);
  }
  printf("  [%.0f s, %.2f GB]\n", now(), memNow() / 1e9);
  // forward: at most 4 (then 5) moves into that ball; two turns of one axis in a row are tried in one order only
  std::vector<int> ax;
  for (int i : M.id) ax.push_back(i < 63 ? G.mv[i].ax : (i - 63) / 2);
  std::function<bool(Key, int, int)> dfs = [&](Key k, int left, int last) -> bool {
    if (find(k) <= 4) return true;
    if (!left) return false;
    for (int m = 0; m < 47; m++) {
      if (last >= 0 && ax[m] == ax[last] && m <= last) continue;
      if (dfs(pack(M.mw[m](k & 0xFFFFFF), mx[m](k >> 24 & 0xFFFFFF), (k >> 48 & 1) ^ M.odd[m]), left - 1, m)) return true;
    }
    return false;
  };
  std::atomic<int> in(0), out(0), wrong(0);
  std::mutex mu;
  par(N, 1, [&](size_t a, size_t b, int) {
    for (size_t i = a; i < b; i++) {
      std::mt19937_64 r(atoll(av[4]) * 1000003 + i);
      u32 S = 0, C = 0;
      while (__builtin_popcount(S) < 12) S |= 1u << r() % 24;
      while (__builtin_popcount(C) < 8) C |= 1u << r() % 16;
      const u32 F = G.P12[r() % 12];
      const int p = r() & 1;
      // every second state is chosen among those that the table puts within 8
      const bool t = T8.has(M, S, C, F, p);
      if (i % 2 && !t) {
        for (;;) {
          S = C = 0;
          while (__builtin_popcount(S) < 12) S |= 1u << r() % 24;
          while (__builtin_popcount(C) < 8) C |= 1u << r() % 16;
          if (T8.has(M, S, C, F, p)) break;
        }
      }
      const bool want = T8.has(M, S, C, F, p), got = dfs(pack(S, C | F, p), 4, -1);
      (got ? in : out)++;
      if (want != got) wrong++;
    }
  });
  printf("%d random start states: plain search finds %d within 8 and %d beyond; %d disagree with the table  [%.0f s, peak %.2f GB]\n", N, (int)in, (int)out,
         (int)wrong, now(), memPeak / 1e9);
  return wrong != 0;
}
