// s3.cpp -- merged stage 3 with 33 moves (or the 29 old ones): balls around the goals, and what lies within some more steps of them.
//   s3 test SET                      the fast code against the plain code of s3model.h
//   s3 nest DIR SET BIG N            the balls of radius BIG-4 .. BIG-1 and 4 .. 1 more moves against the ball of radius BIG on N random groups
//   s3 build DIR SET D KEEP...       layers 0..D with their exact numbers of states; saves the balls of the radii KEEP and the small balls 0..7
//   s3 groups DIR SET D k IN OUT     for every (row, group) in IN: which of its 4,900 slots are within D + k moves
//   s3 solve DIR SET D k IN OUT      explicit solutions of at most D + k moves for the states in IN
//   s3 old15 DIR OUT                 the states of three rows that need more than 14 of the 29 old moves
//   s3 sample DIR SET D k N SEED OUT random (row, group)s for "groups"
// A BALL of radius d is stored by rows: for each of the 6 groups the sorted slots within d moves, as differences in bytes.
//   ball(d+1) of a row = ball(d) of the row and, for every move m, m^-1 of ball(d) of the row of m P.
#include <atomic>
#include <random>
#include "s3model.h"

struct Map {  // slot of a neighbour -> slot of the row, both inside their group:  X[selR[rb]][u] + Y[selU[u]][rb]
  u16 X[2][35], Y[2][140];
  u8 selU[35], selR[140];
  bool swap;  // the r-set of the neighbour is the u-set here; then selU = 0, otherwise selR = 0
};
static u16 DEC[4900];  // slot -> u | rb << 8

static const int W = 77;  // words of 4,900 bits
struct Ball {
  static const int JB = 10;  // rows of a block
  Big<u8> d;
  Big<u32> off;  // start of a row inside its block, ~0 = nothing
  std::vector<u64> base;
  std::atomic<u64> used{0};
  int radius = -1;
  void make(u32 rows, u64 bytes) {
    d.make(bytes);
    off.make(rows);
    base.assign((rows >> JB) + 1, 0);
    used = 0;
  }
  void drop() { d.drop(), off.drop(), base.clear(), used = 0; }
  const u8* at(u32 row) const { return d.p + base[row >> JB] + off[row]; }
  bool any(u32 row) const { return off[row] != ~0u; }
  // the bytes of a group
  void group(u32 row, int g, const u8*& a, const u8*& b) const {
    if (!any(row)) {
      a = b = nullptr;
      return;
    }
    const u8* p = at(row);
    u16 e[6];
    memcpy(e, p, 12);
    a = p + 12 + (g ? e[g - 1] : 0);
    b = p + 12 + e[g];
  }
  template<class F> static void each(const u8* a, const u8* b, F f) {
    int s = -1;
    while (a < b) {
      const int c = *a++;
      if (c == 255) s += 255;
      else f(s += c + 1);
    }
  }
  bool has(u32 row, int slot) const {
    const u8 *a, *b;
    group(row, slot / S3Model::NG, a, b);
    const int want = slot % S3Model::NG;
    bool yes = false;
    each(a, b, [&](int s) { yes |= s == want; });
    return yes;
  }
  void save(const std::string& fn) const {
    FILE* f = fopen((fn + ".tmp").c_str(), "wb");
    const u64 h[4] = {off.n, base.size(), used, (u64)radius};
    bool ok = f && fwrite(h, 8, 4, f) == 4 && fwrite(base.data(), 8, base.size(), f) == base.size() && fwrite(off.p, 4, off.n, f) == off.n;
    for (u64 i = 0; ok && i < used; i += 1 << 26) ok = fwrite(d.p + i, 1, std::min<u64>(1 << 26, used - i), f) == std::min<u64>(1 << 26, used - i);
    NEED(ok && !fclose(f) && !rename((fn + ".tmp").c_str(), fn.c_str()), "cannot write %s", fn.c_str());
  }
  void load(const std::string& fn) {
    FILE* f = fopen(fn.c_str(), "rb");
    u64 h[4];
    NEED(f && fread(h, 8, 4, f) == 4, "cannot read %s", fn.c_str());
    make(h[0], h[2]);
    radius = h[3];
    used = h[2];
    bool ok = base.size() == h[1] && fread(base.data(), 8, base.size(), f) == base.size() && fread(off.p, 4, off.n, f) == off.n;
    for (u64 i = 0; ok && i < used; i += 1 << 26) ok = fread(d.p + i, 1, std::min<u64>(1 << 26, used - i), f) == std::min<u64>(1 << 26, used - i);
    NEED(ok && fgetc(f) == EOF, "cannot read %s", fn.c_str());
    fclose(f);
  }
};

struct S3 {
  const S3Model& M;
  static const int HB = 25;
  static constexpr u32 NROW = 14999140;
  Big<u64> rep;  // the smallest image, 12 hexadecimal digits; the last 16 bits hold the order of the stabilizer
  Big<u64> tab;  // the first 10 digits (they fix an even permutation) << 24 | row
  u32 n = 0;
  int T;  // steps
  struct Im {
    V16 t1, t2;
  };
  std::vector<Im> im;          // [t * 16 + g], t = 0: no step, else step t-1; then symmetry g.  g < 8: t2[P[t1]], g >= 8: t2[P^-1[t1]]
  std::vector<Map> maps;
  std::vector<u16> mapOf;      // [(t * 16 + g) * 6 + group of the neighbour]
  std::vector<u8> grp;         // [(t * 16 + g) * 6 + group of the row] = group of the neighbour
  std::vector<int> byAxis[3][4];  // steps (numbers t from 1) of an axis with a price

  explicit S3(const S3Model& m) : M(m) {
    T = M.steps.size();
    for (int t = 1; t <= T; t++) byAxis[M.steps[t - 1].ax][M.steps[t - 1].price].push_back(t);
    for (int i = 0; i < 4900; i++) DEC[i] = i / 140 | i % 140 << 8;
    tables();
  }
  void tables() {
    im.resize((T + 1) * 16);
    mapOf.resize((T + 1) * 96);
    grp.resize((T + 1) * 96);
    std::vector<std::vector<Map>> own(T + 1);
    Act none;
    memset(&none, 0, sizeof none);
    for (int i = 0; i < 16; i++) none.a[i] = none.h[i] = none.au[i] = none.hu[i] = i;
    for (int i = 0; i < 256; i++) none.u[i] = none.r[i] = none.f[i] = i;
    par(T + 1, 1, [&](size_t t, size_t, int) {
      const Act& A = t ? M.stepAct[t - 1] : none;
      for (int g = 0; g < 16; g++) {
        const Act& S = M.symAct[g];
        u8 t1[16], t2[16];
        for (int i = 0; i < 16; i++) {
          if (!S.swapWing) t1[S.a[A.a[i]]] = i, t2[i] = S.h[A.h[i]];
          else t1[S.h[A.h[i]]] = i, t2[i] = S.a[A.a[i]];
        }
        im[t * 16 + g] = {vld1q_u8(t1), vld1q_u8(t2)};
        // the slots, one by one, with the plain code
        std::vector<u16> inv(S3Model::NS, 0xFFFF);
        u8 id[12];
        for (int i = 0; i < 12; i++) id[i] = i;
        for (int s = 0; s < S3Model::NS; s++) {
          const int v = M.slot(S3Model::apply(S, S3Model::apply(A, M.ofSlot(id, s))));
          NEED(inv[v] == 0xFFFF, "two slots with one image");
          inv[v] = s;
        }
        for (int k = 0; k < 6; k++) {  // group k of the neighbour
          const u16* q = &inv[k * 4900];
          const int home = q[0] / 4900;
          grp[(t * 16 + g) * 6 + home] = k;
          Map m;
          memset(&m, 0, sizeof m);
          m.swap = S.swapSpot;
          bool two = false;
          for (int s = 0; s < 4900; s++) NEED(q[s] / 4900 == home, "a group is broken up");
          if (!m.swap) {
            for (int u = 0; u < 35; u++) {
              m.X[0][u] = m.X[1][u] = q[u * 140] % 4900 / 140 * 140;
              u16 y[140];
              for (int rb = 0; rb < 140; rb++) y[rb] = q[u * 140 + rb] % 4900 - m.X[0][u];
              if (!u) memcpy(m.Y[0], y, sizeof y), memcpy(m.Y[1], y, sizeof y);
              else if (memcmp(y, m.Y[0], sizeof y)) {
                if (!two) memcpy(m.Y[1], y, sizeof y), two = true;
                m.selU[u] = 1;
              }
            }
          } else {
            for (int rb = 0; rb < 140; rb++) {
              m.Y[0][rb] = m.Y[1][rb] = q[rb] % 4900 / 140 * 140 + (q[rb] & 1);
              u16 x[35];
              for (int u = 0; u < 35; u++) x[u] = q[u * 140 + rb] % 4900 - m.Y[0][rb];
              if (!rb) memcpy(m.X[0], x, sizeof x), memcpy(m.X[1], x, sizeof x);
              else if (memcmp(x, m.X[0], sizeof x)) {
                if (!two) memcpy(m.X[1], x, sizeof x), two = true;
                m.selR[rb] = 1;
              }
            }
          }
          for (int s = 0; s < 4900; s++)  // the short form gives every slot
            NEED(m.X[m.selR[s % 140]][s / 140] + m.Y[m.selU[s / 140]][s % 140] == q[s] % 4900, "the map does not split");
          size_t j = 0;
          while (j < own[t].size() && memcmp(&own[t][j], &m, sizeof m)) j++;
          if (j == own[t].size()) own[t].push_back(m);
          mapOf[(t * 16 + g) * 6 + k] = j;
        }
      }
    });
    for (int t = 0; t <= T; t++) {
      for (int i = 0; i < 96; i++) mapOf[t * 96 + i] += maps.size();
      maps.insert(maps.end(), own[t].begin(), own[t].end());
    }
  }
  static V16 invert(V16 P) {
    u8 a[16], b[16];
    vst1q_u8(a, P);
    for (int i = 0; i < 16; i++) b[a[i]] = i;
    return vld1q_u8(b);
  }
  // smallest image of step t applied to P, and the symmetry that gives it
  u64 canon(int t, V16 P, V16 Q, int& gBest) const {
    const Im* q = &im[t * 16];
    u64 best = ~0ull;
    int gb = 0;
    for (int g = 0; g < 16; g += 2) {
      const V16 Z = g < 8 ? P : Q;
      const V16 a = vqtbl1q_u8(q[g].t2, vqtbl1q_u8(Z, q[g].t1)), b = vqtbl1q_u8(q[g + 1].t2, vqtbl1q_u8(Z, q[g + 1].t1));
      const uint64x2_t w = vreinterpretq_u64_u8(vrev64q_u8(vsliq_n_u8(vuzp2q_u8(a, b), vuzp1q_u8(a, b), 4)));
      const u64 x = vgetq_lane_u64(w, 0), y = vgetq_lane_u64(w, 1);
      gb = x < best ? g : gb;
      best = x < best ? x : best;
      gb = y < best ? g + 1 : gb;
      best = y < best ? y : best;
    }
    gBest = gb;
    return best;
  }
  static u32 hashOf(u64 key) { return ((key >> 24) * 0x9E3779B97F4A7C15ull) >> (64 - HB); }
  u32 find(u64 key) const {
    const u64 k = key >> 24;
    for (u32 h = hashOf(key);; h = (h + 1) & ((1u << HB) - 1)) {
      const u64 e = tab[h];
      if (e >> 24 == k) return e & 0xFFFFFF;
      if (e == ~0ull) return ~0u;
    }
  }
  void rows() {
    std::vector<std::vector<u64>> part(1320);
    std::vector<std::array<int, 3>> pre;
    for (int i = 0; i < 12; i++)
      for (int j = 0; j < 12; j++)
        for (int k = 0; k < 12; k++)
          if (i != j && j != k && i != k) pre.push_back({i, j, k});
    par(1320, 1, [&](size_t job, size_t, int) {
      u8 p[16];
      for (int i = 12; i < 16; i++) p[i] = i;
      for (int i = 0; i < 3; i++) p[i] = pre[job][i];
      const Im* q = &im[0];
      auto rec = [&](auto&& self, int k, u32 freeSet, int par) -> void {
        if (k == 12) {
          if (par) return;
          const V16 P = vld1q_u8(p);
          const u64 me = S3Model::pack(P);
          int st = 1;
          V16 Q = P;
          for (int g = 0; g < 16; g++) {
            if (g == 8) Q = invert(P);
            if (M.symRow[g] == identityRow()) continue;
            const u64 x = S3Model::pack(vqtbl1q_u8(q[g].t2, vqtbl1q_u8(g < 8 ? P : Q, q[g].t1)));
            if (x < me) return;
            st += x == me;
          }
          part[job].push_back((me & ~0xFFFFull) | st);
          return;
        }
        int smaller = 0;
        for (u32 f = freeSet; f; f &= f - 1, smaller++) {
          const int v = __builtin_ctz(f);
          p[k] = v;
          self(self, k + 1, freeSet & ~(1u << v), par ^ (smaller & 1));
        }
      };
      u32 fr = 0xFFF;
      int pr = 0;
      for (int i = 0; i < 3; i++) {
        pr ^= __builtin_popcount(fr & ((1u << p[i]) - 1)) & 1;
        fr &= ~(1u << p[i]);
      }
      rec(rec, 3, fr, pr);
    });
    std::vector<u64> at(1321, 0);
    for (int i = 0; i < 1320; i++) at[i + 1] = at[i] + part[i].size();
    n = at[1320];
    NEED(n == NROW, "%u rows", n);
    rep.make(n);
    tab.make(size_t(1) << HB);
    par(1u << HB, 1 << 20, [&](size_t a, size_t b, int) { memset(&tab[a], 255, 8 * (b - a)); });
    std::atomic<u64> states{0};
    par(1320, 1, [&](size_t j, size_t, int) {
      u64 s = 0;
      for (size_t i = 0; i < part[j].size(); i++) {
        const u64 key = part[j][i];
        const u32 r = at[j] + i;
        rep[r] = key;
        s += 16 / (key & 0xFFFF);
        u32 h = hashOf(key);
        for (u64 e = ~0ull; !__atomic_compare_exchange_n(&tab[h], &e, (key >> 24) << 24 | r, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED); e = ~0ull)
          h = (h + 1) & ((1u << HB) - 1);
      }
      states += s;
      std::vector<u64>().swap(part[j]);
    });
    NEED(states == 239500800, "the rows stand for %llu matchings", (u64)states);
    printf("%u rows; they stand for 12!/2 matchings  [%.0f s, %.2f GB]\n", n, now(), memNow() / 1e9);
  }
  int identityRow() const {
    static const int k = [&] {
      for (int s : M.G.frame16)
        if (M.G.sym[s] == identity()) return s;
      return -1;
    }();
    return k;
  }

  // bits |= images of a list / of a set of slots
  static void pull(const u8* a, const u8* b, const Map& m, u64* bits) {
    if (!m.swap)
      Ball::each(a, b, [&](int s) {
        const int u = DEC[s] & 255, rb = DEC[s] >> 8, t = m.X[0][u] + m.Y[m.selU[u]][rb];
        bits[t >> 6] |= 1ull << (t & 63);
      });
    else
      Ball::each(a, b, [&](int s) {
        const int u = DEC[s] & 255, rb = DEC[s] >> 8, t = m.Y[0][rb] + m.X[m.selR[rb]][u];
        bits[t >> 6] |= 1ull << (t & 63);
      });
  }
  static void pullBits(const u64* x, const Map& m, u64* bits) {
    for (int w = 0; w < W; w++)
      for (u64 v = x[w]; v; v &= v - 1) {
        const int s = 64 * w + __builtin_ctzll(v), u = DEC[s] & 255, rb = DEC[s] >> 8, t = m.X[m.selR[rb]][u] + m.Y[m.selU[u]][rb];
        bits[t >> 6] |= 1ull << (t & 63);
      }
  }
  struct Nb {
    int t, g;
    u32 row;
    u64 key;
  };
  // rows of the neighbours by the steps in nb[].t
  void neighbours(u32 row, Nb* nb, int cnt) const {
    const V16 P = S3Model::unpack((rep[row] & ~0xFFFFull)), Q = invert(P);
    for (int i = 0; i < cnt; i++) {
      nb[i].key = canon(nb[i].t, P, Q, nb[i].g);
      __builtin_prefetch(&tab[hashOf(nb[i].key)]);
    }
    for (int i = 0; i < cnt; i++) {
      nb[i].row = find(nb[i].key);
      NEED(nb[i].row != ~0u, "a neighbour is not a row");
    }
  }
  u64 next(const Ball& A, Ball& B, u64 room) const {  // B = ball of the next radius; returns its number of states
    B.make(n, room);
    B.radius = A.radius + 1;
    std::vector<int> one;
    for (int ax = 0; ax < 3; ax++) one.insert(one.end(), byAxis[ax][1].begin(), byAxis[ax][1].end());
    std::atomic<u64> states{0}, slots{0};
    const size_t jobs = B.base.size();
    par(jobs, 4, [&](size_t ja, size_t jb, int) {
      std::vector<u8> buf((1 << Ball::JB) * 2000);
      std::vector<u64> bits(6 * W);
      std::vector<Nb> nb(one.size());
      u64 st = 0, sl = 0;
      for (size_t j = ja; j < jb; j++) {
        size_t len = 0;
        const u32 r0 = j << Ball::JB, r1 = std::min<u64>(n, (j + 1) << Ball::JB);
        for (u32 r = r0; r < r1; r++) {
          for (size_t i = 0; i < one.size(); i++) nb[i].t = one[i];
          neighbours(r, nb.data(), one.size());
          for (auto& x : nb) __builtin_prefetch(&A.off[x.row]);
          for (auto& x : nb)
            if (A.any(x.row)) __builtin_prefetch(A.at(x.row));
          bool some = A.any(r);
          for (auto& x : nb) some |= A.any(x.row);
          if (!some) {
            B.off[r] = ~0u;
            continue;
          }
          std::fill(bits.begin(), bits.end(), 0);
          for (int k = 0; k < 6; k++) {
            const u8 *a, *b;
            u64* o = &bits[k * W];
            A.group(r, k, a, b);
            Ball::each(a, b, [&](int s) { o[s >> 6] |= 1ull << (s & 63); });
            for (auto& x : nb) {
              const int e = (x.t * 16 + x.g) * 6, kk = grp[e + k];
              A.group(x.row, kk, a, b);
              if (a < b) pull(a, b, maps[mapOf[e + kk]], o);
            }
          }
          if (buf.size() < len + 12 + 2 * S3Model::NS) buf.resize(2 * buf.size() + 12 + 2 * S3Model::NS);
          u8* p = &buf[len];
          u16 e[6];
          size_t q = 12;
          u64 c = 0;
          for (int k = 0; k < 6; k++) {
            int last = -1;
            for (int w = 0; w < W; w++)
              for (u64 v = bits[k * W + w]; v; v &= v - 1) {
                const int s = 64 * w + __builtin_ctzll(v);
                int gap = s - last - 1;
                for (; gap >= 255; gap -= 255) p[q++] = 255;
                p[q++] = gap;
                last = s;
                c++;
              }
            NEED(q - 12 < 65536, "long row");
            e[k] = q - 12;
          }
          if (!c) {
            B.off[r] = ~0u;
            continue;
          }
          memcpy(p, e, 12);
          B.off[r] = len;
          len += q;
          st += c * (64 / (rep[r] & 0xFFFF));
          sl += c;
        }
        const u64 at = B.used.fetch_add(len);
        NEED(at + len <= B.d.n, "no room for the ball: %.2f GB", (at + len) / 1e9);
        B.base[j] = at;
        memcpy(B.d.p + at, buf.data(), len);
      }
      states += st, slots += sl;
    });
    printf("  radius %2d: %llu slots, %.2f GB  [%.0f s, %.2f GB in use]\n", B.radius, (u64)slots, B.used / 1e9, now(), memNow() / 1e9);
    return states;
  }
  void start(Ball& B) const {
    B.make(n, 100);
    B.radius = 0;
    memset(B.off.p, 255, 4ull * n);
    u32 row;
    int s;
    where(M.goal(), row, s);
    u16 e[6];
    for (int k = 0; k < 6; k++) e[k] = k >= s / 4900;
    memcpy(B.d.p, e, 12);
    B.d.p[12] = s % 4900;
    NEED(s % 4900 < 255, "slot of the goal");
    B.used = 13;
    // the block of the row starts at 0, all others are empty
    B.off[row] = 0;
  }
  void where(const State& s, u32& row, int& slot) const {
    u8 t[16];
    memcpy(t, s.P, 12);
    for (int i = 12; i < 16; i++) t[i] = i;
    const V16 P = vld1q_u8(t);
    int g;
    const u64 key = canon(0, P, invert(P), g);
    row = find(key);
    NEED(row != ~0u, "not a row (is P even?)");
    slot = M.slot(S3Model::apply(M.symAct[g], s));
  }
  // out |= the slots of (row, group) that are within k more moves of the ball; the first step is not of the given axis
  struct Scratch {
    u64 b[8][W];
  };
  void within(const Ball& B, u32 row, int group, int k, int axis, u64* out, Scratch& z) const {
    const u8 *a, *b;
    B.group(row, group, a, b);
    Ball::each(a, b, [&](int s) { out[s >> 6] |= 1ull << (s & 63); });
    if (!k) return;
    Nb nb[96];
    int cnt = 0;
    for (int price = 1; price <= std::min(k, 3); price++)
      for (int ax = 0; ax < 3; ax++)
        if (ax != axis)
          for (int t : byAxis[ax][price]) nb[cnt++].t = t;
    neighbours(row, nb, cnt);
    const int last = k;
    for (int i = 0; i < cnt; i++)
      if (M.steps[nb[i].t - 1].price == last) __builtin_prefetch(&B.off[nb[i].row]);
    for (int i = 0; i < cnt; i++)
      if (M.steps[nb[i].t - 1].price == last && B.any(nb[i].row)) __builtin_prefetch(B.at(nb[i].row));
    for (int i = 0; i < cnt; i++) {
      const Step& s = M.steps[nb[i].t - 1];
      const int e = (nb[i].t * 16 + nb[i].g) * 6, kk = grp[e + group];
      const Map& m = maps[mapOf[e + kk]];
      if (s.price == last) {
        B.group(nb[i].row, kk, a, b);
        pull(a, b, m, out);
      } else {
        u64* o = z.b[k];
        memset(o, 0, 8 * W);
        // the neighbour is seen through the symmetry that makes it a row, and that may exchange the x and y axes
        within(B, nb[i].row, kk, k - s.price, M.symAct[nb[i].g].swapSpot && s.ax < 2 ? 1 - s.ax : s.ax, o, z);
        pullBits(o, m, out);
        if (axis < 0 && count(out) == 4900) return;
      }
    }
  }
  static int count(const u64* b) {
    int c = 0;
    for (int w = 0; w < W; w++) c += __builtin_popcountll(b[w]);
    return c;
  }
};

//---------------------------------------------------------------------------------------------- solutions
struct Small {  // a small ball as a sorted list of row << 16 | slot
  std::vector<u64> v;
  bool has(u32 row, int slot) const { return std::binary_search(v.begin(), v.end(), (u64)row << 16 | slot); }
  void load(const std::string& fn) {
    FILE* f = fopen(fn.c_str(), "rb");
    NEED(f, "cannot read %s", fn.c_str());
    fseek(f, 0, SEEK_END);
    v.resize(ftell(f) / 8);
    fseek(f, 0, SEEK_SET);
    NEED(fread(v.data(), 8, v.size(), f) == v.size(), "cannot read %s", fn.c_str());
    fclose(f);
  }
};
static const int NSMALL = 7;
struct Solver {
  const S3& Z;
  const Ball& B;
  Small small[NSMALL + 1];
  Solver(const S3& z, const Ball& b, const std::string& stem) : Z(z), B(b) {
    for (int d = 0; d <= NSMALL; d++) small[d].load(stem + "_small" + std::to_string(d));
  }
  bool in(int d, const State& s) const {  // d = radius of B, or at most NSMALL
    u32 row;
    int slot;
    Z.where(s, row, slot);
    return d == B.radius ? B.has(row, slot) : small[d].has(row, slot);
  }
  // steps to a state in the ball of radius d, of total price at most k
  bool reach(const State& s, int d, int k, int axis, std::vector<int>& path) const {
    if (in(d, s)) return true;
    for (size_t t = 0; t < Z.M.steps.size(); t++) {
      const Step& e = Z.M.steps[t];
      if (e.ax == axis || e.price > k) continue;
      path.push_back(t);
      if (reach(S3Model::apply(Z.M.stepAct[t], s), d, k - e.price, e.ax, path)) return true;
      path.pop_back();
    }
    return false;
  }
  // a solution of at most radius + k moves, or false
  bool solve(State s, int k, std::vector<int>& moves) const {
    moves.clear();
    int d = B.radius;
    std::vector<int> path;
    for (int j = 0;; j++) {
      bool ok = false;
      for (int q = 0; q <= k && !ok; q++) {  // the nearest way first
        path.clear();
        ok = reach(s, d, q, -1, path);
      }
      if (!ok) {
        NEED(j == 0, "a state of the ball of radius %d has no way down", d);
        return false;
      }
      for (int t : path) {
        for (int m : Z.M.steps[t].moves) moves.push_back(m);
        s = S3Model::apply(Z.M.stepAct[t], s);
      }
      if (d == 0) return true;
      const int to = d > NSMALL ? NSMALL : d - 1;
      k = d - to;
      d = to;
    }
  }
};

static State randomState(const S3Model& M, std::mt19937_64& g) {
  State s;
  u8 p[12];
  for (int i = 0; i < 12; i++) p[i] = i;
  for (int i = 11; i > 0; i--) std::swap(p[i], p[g() % (i + 1)]);
  if (oddPerm(p, 12)) std::swap(p[0], p[1]);
  memcpy(s.P, p, 12);
  s.u = M.s70[g() % 70];
  s.r = M.s70[g() % 70];
  s.f = M.s6[g() % 6] ^ (g() & 1 ? 255 : 0);
  s.b = g() & 1;
  return s;
}
static bool readState(FILE* f, State& s) {
  int v[16];
  for (int i = 0; i < 16; i++)
    if (fscanf(f, "%d", &v[i]) != 1) return false;
  for (int i = 0; i < 12; i++) s.P[i] = v[i];
  s.u = v[12], s.r = v[13], s.f = v[14], s.b = v[15];
  return true;
}
static void writeState(FILE* f, const State& s) {
  for (int i = 0; i < 12; i++) fprintf(f, "%d ", s.P[i]);
  fprintf(f, " %d %d %d %d", s.u, s.r, s.f, s.b);
}

static void test(const S3Model& M, const S3& Z) {
  std::mt19937_64 g(11);
  for (int z = 0; z < 200000; z++) {
    const State s = randomState(M, g);
    // the smallest image, plain
    u64 best = ~0ull;
    for (auto& a : M.symAct) best = std::min(best, S3Model::packP(S3Model::apply(a, s).P));
    int gg;
    const V16 P = S3Model::unpack(S3Model::packP(s.P));
    NEED(Z.canon(0, P, S3::invert(P), gg) == best && S3Model::packP(S3Model::apply(M.symAct[gg], s).P) == best, "smallest image");
    const int t = g() % M.steps.size();
    const State v = S3Model::apply(M.stepAct[t], s);
    int g2;
    const u64 k1 = Z.canon(t + 1, P, S3::invert(P), g2);
    const State c = S3Model::apply(M.symAct[g2], v);
    NEED(k1 == S3Model::packP(c.P), "smallest image after a step");
    // symmetries act as a group on states up to the complements, and a step followed by a symmetry is a symmetry followed by a step
    const int h1 = g() % 16, h2 = g() % 16;
    const Perm hh = then(M.G.sym[M.symRow[h1]], M.G.sym[M.symRow[h2]]);
    int h3 = 0;
    while (!(M.G.sym[M.symRow[h3]] == hh)) h3++;
    const State a = S3Model::apply(M.symAct[h2], S3Model::apply(M.symAct[h1], s)), b = S3Model::apply(M.symAct[h3], s);
    NEED(!memcmp(a.P, b.P, 12) && M.slot(a) == M.slot(b), "the symmetries do not act as a group");
    const Perm con = then(then(inverse(M.G.sym[M.symRow[h1]]), M.moves[t % M.moves.size()]), M.G.sym[M.symRow[h1]]);
    const auto it = std::find(M.moves.begin(), M.moves.end(), con);
    NEED(it != M.moves.end(), "the moves are not closed under the symmetries");
    const Act m1 = M.act(M.moves[t % M.moves.size()], false), m2 = M.act(con, false);
    const State x = S3Model::apply(M.symAct[h1], S3Model::apply(m1, s)), y = S3Model::apply(m2, S3Model::apply(M.symAct[h1], s));
    NEED(!memcmp(x.P, y.P, 12) && M.slot(x) == M.slot(y), "a move and a symmetry");
  }
  printf("fast and plain code agree on 200,000 random states; symmetries form a group and permute the moves\n");
}

int main(int ac, char** av) {
  guard(6.85, 8);
  NEED(ac >= 3, "usage: see the head of the file");
  const std::string mode = av[1];
  const Geo G;
  auto info = [](const S3Model& M, const S3& Z) {
    int c[4] = {0};
    for (auto& s : M.steps) c[s.price]++;
    printf("%zu moves; %zu steps: %d of price 1, %d of price 2, %d of price 3; %zu slot maps  [%.1f s]\n", M.moves.size(), M.steps.size(), c[1], c[2], c[3], Z.maps.size(), now());
  };
  auto stem = [](const std::string& dir, int set) { return dir + "/s3_" + std::to_string(set); };
  if (mode == "test") {
    const S3Model M(G, atoi(av[2]));
    const S3 Z(M);
    info(M, Z);
    test(M, Z);
    printf("RESULT s3 test: right\n");
    return 0;
  }
  if (mode == "build") {
    NEED(ac >= 5, "usage");
    const int set = atoi(av[3]), D = atoi(av[4]);
    std::set<int> keep;
    for (int i = 5; i < ac; i++) keep.insert(atoi(av[i]));
    const S3Model M(G, set);
    S3 Z(M);
    info(M, Z);
    test(M, Z);
    Z.rows();
    Ball A;
    Z.start(A);
    u64 before = 0;
    for (int d = 0;; d++) {
      u64 all = 0;
      if (d) {
        Ball B;
        const double room = d < 8 ? 0.5e9 : d == 8 ? 0.6e9 : d == 9 ? 0.9e9 : 5.5e9;
        all = Z.next(A, B, room);
        A.drop();
        std::swap(A.d, B.d), std::swap(A.off, B.off), A.base.swap(B.base);
        A.used = (u64)B.used, A.radius = B.radius;
      } else all = 4;
      printf("depth %2d: %llu states\n", d, all - before);
      before = all;
      if (d <= NSMALL) {
        std::vector<u64> v;
        for (u32 r = 0; r < Z.n; r++)
          for (int k = 0; k < 6 && A.any(r); k++) {
            const u8 *a, *b;
            A.group(r, k, a, b);
            Ball::each(a, b, [&](int s) { v.push_back((u64)r << 16 | (k * 4900 + s)); });
          }
        FILE* f = fopen((stem(av[2], set) + "_small" + std::to_string(d)).c_str(), "wb");
        NEED(f && fwrite(v.data(), 8, v.size(), f) == v.size() && !fclose(f), "cannot write");
      }
      if (keep.count(d)) A.save(stem(av[2], set) + "_ball" + std::to_string(d));
      if (d == D) break;
    }
    printf("RESULT s3 build: set %d up to depth %d  [%.0f s, peak %.2f GB]\n", set, D, now(), memPeak / 1e9);
    return 0;
  }
  if (mode == "groups") {
    NEED(ac == 8, "usage");
    const int set = atoi(av[3]), k = atoi(av[5]);
    const S3Model M(G, set);
    S3 Z(M);
    info(M, Z);
    Z.rows();
    Ball B;
    B.load(stem(av[2], set) + "_ball" + av[4]);
    printf("ball of radius %d loaded  [%.0f s, %.2f GB]\n", B.radius, now(), memNow() / 1e9);
    // IN: 8-byte numbers, 12 digits of P (a smallest image) and the group in the last digit
    std::vector<u64> in;
    FILE* f = fopen(av[6], "rb");
    NEED(f, "cannot read %s", av[6]);
    for (u64 x; fread(&x, 8, 1, f) == 1;) in.push_back(x);
    fclose(f);
    std::atomic<u64> full{0}, slots{0}, done{0};
    std::atomic<int> say{(int)(now() / 30)};
    f = fopen((std::string(av[7]) + ".tmp").c_str(), "wb");
    NEED(f, "cannot write %s", av[7]);
    std::vector<u64> out;
    for (size_t base = 0; base < in.size(); base += 65536) {  // in parts, to keep the memory small
      const size_t cnt = std::min<size_t>(65536, in.size() - base);
      out.assign(cnt * W, 0);
      par(cnt, 16, [&](size_t a, size_t b, int) {
        auto z = std::make_unique<S3::Scratch>();
        for (size_t i = a; i < b; i++) {
          const u64 key = in[base + i];
          const u32 row = Z.find(key | 0xCDEF);
          NEED(row != ~0u && (Z.rep[row] >> 16) == (key >> 16) && (key & 0xFFFF) < 6, "line %zu is not a row", base + i);
          Z.within(B, row, key & 7, k, -1, &out[i * W], *z);
          const int c = S3::count(&out[i * W]);
          full += c == 4900;
          slots += c;
        }
        const u64 d = done += b - a;
        if ((int)(now() / 30) > say) {
          say = now() / 30;
          printf("  %llu of %zu groups, %llu of them complete  [%.0f s, %.2f GB]\n", d, in.size(), (u64)full, now(), memNow() / 1e9);
        }
      });
      NEED(fwrite(out.data(), 8, out.size(), f) == out.size(), "cannot write %s", av[7]);
    }
    NEED(!fclose(f) && !rename((std::string(av[7]) + ".tmp").c_str(), av[7]), "cannot write %s", av[7]);
    printf("RESULT s3 groups: %zu groups, %llu complete, %llu of %llu slots within %d + %d moves  [%.0f s, peak %.2f GB]\n", in.size(), (u64)full,
           (u64)slots, (u64)in.size() * 4900, B.radius, k, now(), memPeak / 1e9);
    return 0;
  }
  if (mode == "nest") {  // s3 nest DIR SET BIG N: from the balls of radius BIG-1 .. (small ones are rebuilt here) k more moves give the ball BIG
    NEED(ac == 6, "usage");
    const int set = atoi(av[3]), big = atoi(av[4]), N = atoi(av[5]);
    const S3Model M(G, set);
    S3 Z(M);
    info(M, Z);
    Z.rows();
    Ball top;
    top.load(stem(av[2], set) + "_ball" + av[4]);
    Ball A;
    Z.start(A);
    int wrong = 0;
    for (int d = 1; d < big; d++) {
      Ball B;
      Z.next(A, B, d < 8 ? 0.5e9 : 0.6e9);
      A.drop();
      std::swap(A.d, B.d), std::swap(A.off, B.off), A.base.swap(B.base);
      A.used = (u64)B.used, A.radius = B.radius;
      const int k = big - d;
      if (k > 4) continue;
      std::atomic<u64> miss{0}, extra{0}, all{0};
      const int cnt = k == 4 ? N / 16 : N;
      par(cnt, 4, [&](size_t a, size_t b, int) {
        auto z = std::make_unique<S3::Scratch>();
        for (size_t i = a; i < b; i++) {
          std::mt19937_64 g(i * 7919 + d);
          const u32 row = g() % Z.n;
          const int gr = g() % 6;
          u64 got[W] = {0}, want[W] = {0};
          Z.within(A, row, gr, k, -1, got, *z);
          const u8 *x, *y;
          top.group(row, gr, x, y);
          Ball::each(x, y, [&](int s) { want[s >> 6] |= 1ull << (s & 63); });
          for (int w = 0; w < W; w++) miss += __builtin_popcountll(want[w] & ~got[w]), extra += __builtin_popcountll(got[w] & ~want[w]), all += __builtin_popcountll(want[w]);
        }
      });
      printf("ball %d + %d moves = ball %d on %d random groups: %llu slots, %llu missing, %llu too many  [%.0f s]\n", d, k, big, cnt, (u64)all, (u64)miss, (u64)extra, now());
      wrong += miss || extra;
    }
    printf("RESULT s3 nest: %s\n", wrong ? "WRONG" : "right");
    return wrong;
  }
  if (mode == "sample") {
    NEED(ac == 9, "usage");
    const S3Model M(G, atoi(av[3]));
    std::mt19937_64 g(atoi(av[7]));
    S3 Z(M);
    FILE* f = fopen(av[8], "wb");
    for (int i = 0; i < atoi(av[6]); i++) {
      const State s = randomState(M, g);
      int gg;
      const V16 P = S3Model::unpack(S3Model::packP(s.P));
      const u64 key = (Z.canon(0, P, S3::invert(P), gg) & ~0xFFFFull) | g() % 6;
      fwrite(&key, 8, 1, f);
    }
    NEED(!fclose(f), "cannot write");
    return 0;
  }
  if (mode == "solve") {
    NEED(ac == 8, "usage");
    const int set = atoi(av[3]), k = atoi(av[5]);
    const S3Model M(G, set);
    S3 Z(M);
    info(M, Z);
    Z.rows();
    Ball B;
    B.load(stem(av[2], set) + "_ball" + av[4]);
    const Solver S(Z, B, stem(av[2], set));
    std::vector<State> in;
    FILE* f = fopen(av[6], "r");
    NEED(f, "cannot read %s", av[6]);
    for (State s; readState(f, s);) in.push_back(s);
    fclose(f);
    printf("%zu states  [%.0f s, %.2f GB]\n", in.size(), now(), memNow() / 1e9);
    std::vector<std::vector<int>> sol(in.size());
    std::vector<char> ok(in.size());
    std::atomic<int> say{0};
    std::atomic<size_t> done{0};
    par(in.size(), 1, [&](size_t i, size_t, int) {
      ok[i] = S.solve(in[i], k, sol[i]);
      const size_t d = ++done;
      if ((int)(now() / 30) > say) say = now() / 30, printf("  %zu of %zu  [%.0f s]\n", d, in.size(), now());
    });
    f = fopen(av[7], "w");
    NEED(f, "cannot write %s", av[7]);
    std::map<int, int> hist;
    for (size_t i = 0; i < in.size(); i++) {
      writeState(f, in[i]);
      fprintf(f, " :");
      for (int m : sol[i]) fprintf(f, " %d", m);
      fprintf(f, ok[i] ? "\n" : " none\n");
      hist[ok[i] ? (int)sol[i].size() : -1]++;
    }
    NEED(!fclose(f), "cannot write");
    for (auto& h : hist) printf("  length %d: %d states\n", h.first, h.second);
    printf("RESULT s3 solve: %zu states, %d without a solution of at most %d + %d moves  [%.0f s, peak %.2f GB]\n", in.size(), hist.count(-1) ? hist[-1] : 0,
           B.radius, k, now(), memPeak / 1e9);
    return 0;
  }
  if (mode == "old15") {
    // three rows of the log of the old search; all slots of these rows that are not within 14 old moves
    NEED(ac == 4, "usage");
    const S3Model M(G, 29);
    S3 Z(M);
    info(M, Z);
    Z.rows();
    Ball B;
    B.load(stem(av[2], 29) + "_ball9");
    static const int EX[3][12] = {{1, 2, 0, 8, 3, 9, 11, 10, 5, 6, 4, 7}, {2, 9, 11, 0, 6, 3, 7, 8, 5, 10, 1, 4}, {1, 2, 5, 7, 10, 4, 8, 11, 0, 6, 9, 3}};
    FILE* f = fopen(av[3], "w");
    NEED(f, "cannot write %s", av[3]);
    std::set<State> all;
    for (auto& e : EX) {
      // the log numbers the LOW places in another way: first the four on the upright edges (up4.h: WE = 1, see geo_check.cpp), then the others
      State s = M.goal();
      std::vector<int> num;  // our number of the i-th place there
      for (int z = 1; z >= 0; z--)
        for (int i = 0; i < 12; i++)
          if ((abs(G.wing[M.lo[i]][1]) == 1) == z) num.push_back(i);
      for (int i = 0; i < 12; i++) s.P[num[i]] = num[e[i]];
      NEED(!oddPerm(s.P, 12), "an odd matching");
      u32 row;
      int slot;
      Z.where(s, row, slot);
      u8 P[16];
      vst1q_u8(P, S3Model::unpack(Z.rep[row] & ~0xFFFFull));
      std::vector<std::array<u64, W>> bits(6);
      par(6, 1, [&](size_t k, size_t, int) {
        auto z = std::make_unique<S3::Scratch>();
        bits[k].fill(0);
        Z.within(B, row, k, 5, -1, bits[k].data(), *z);
      });
      int far = 0;
      std::set<State> here;
      for (int q = 0; q < S3Model::NS; q++) {
        if (bits[q / 4900][q % 4900 >> 6] >> (q % 4900 & 63) & 1) continue;
        far++;
        for (auto& a : M.symAct) {
          const State t = S3Model::apply(a, M.ofSlot(P, q));
          for (int c = 0; c < 4; c++) {
            State v = t;
            if (c & 1) v.u ^= 255;
            if (c & 2) v.r ^= 255;
            if ((c & 1) ^ (c >> 1)) v.f ^= 255;
            here.insert(v);
          }
        }
      }
      printf("row %u (stabilizer %llu): %d slots, %zu states need more than 14 old moves  [%.0f s]\n", row, Z.rep[row] & 0xFFFF, far, here.size(), now());
      all.insert(here.begin(), here.end());
    }
    for (auto& s : all) writeState(f, s), fprintf(f, "\n");
    NEED(!fclose(f), "cannot write");
    printf("RESULT s3 old15: %zu states in the three rows need more than 14 of the 29 old moves\n", all.size());
    return 0;
  }
  die("unknown mode");
}
