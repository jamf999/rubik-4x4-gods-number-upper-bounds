// bad.cpp -- lists ALL positions one move before the end of a 7-move stage 1 from which stage 2 cannot be put within T = 8 moves.
//   bad list DIR OUT K N      cases k with k % N == K (all of them: 0 1)
//   bad case DIR OUT k        one case;   bad cases: prints the list of cases only
//   bad test PART             the search against brute force: PART = small (4..12 places), 14, 16; or planted pairings on 24 places
//   bad sym DIR LIST N SEED   N positions of LIST and N random ones, moved by a random symmetry and random exchanges of colours: from the definition,
//                             the number of legal labellings within 8 moves stays the same (0 for those of LIST)
//   bad cover DIR d           extra: from which starts of stage 2 is no legal labelling within d = 8 or 9 moves?  (d = 9: from none)
//
// POSITION P = (Q, B, C, p, M): Q = spots of the F/B colours, B = those of colour B, C = spots of the U/D colours, p = parity of the wing
//   permutation, M = which two wings belong together (a perfect matching of the 24 places).  P is one block turn before a goal of stage 1.
// ENDINGS.  All 63 block turns m and all 24 turns r of the whole cube with r m P a goal of stage 1, taken from P itself, so nothing depends on how
//   last moves are grouped.  Two endings that differ by a turn that keeps the F/B axis are the same for stage 2.
// BAD.  A labelling is a set S with one wing of every pair; it is legal iff the permutation (LOW home k -> k-th place of S, its partner -> the
//   partner) has parity p.  P is bad iff no legal S is brought within 8 moves by any ending.
// THE SEARCH (not the one of the author, who fixes the set of the "smaller" wings first and then looks for partners).
//   The places are put in an order.  The top place z gets a partner u, then the top one of the rest, and so on, so every matching is met once.
//   After k pairs let X be the places that are left.  For x = 0, 1 keep the set U_x of all half-size subsets A of X with:  A together with ANY choice
//   of one place from each of the k pairs, in which the number of partners u chosen has parity x, is unreached by all endings.
//   Adding a pair (z, u):   U'_x(A) = U_x(A + z) and U_{1-x}(A + u).
//   After 12 pairs U_x(empty set) = 1 says exactly that all labellings of class x are unreached; the legal class is known from the sign.
//   A partial matching is dropped only when U_0 or U_1 has fewer elements than any completion needs: 2^(10-k) each, among the sets with z.
//   Reached sets come in complementary pairs, so U_x(A) = U_{x+k}(X - A), and only the subsets that hold the top place are stored:
//   2^(23-2k) bits, bit i of the index = the i-th place of X.
#include <arm_neon.h>
#include <random>
#include <utility>
#include "s2model.h"

// Arrays of 2^n bits, n = number of places left without the top one.  cut = the part with index bit U = 0, that bit removed (2^(n-1) bits).
static inline u64 squeeze(u64 x, int u) {  // one word: keeps the 32 bits whose index has bit u = 0
  switch (u) {
    case 0: x &= 0x5555555555555555ull; x = (x | x >> 1) & 0x3333333333333333ull; [[fallthrough]];
    case 1: x &= 0x3333333333333333ull; x = (x | x >> 2) & 0x0F0F0F0F0F0F0F0Full; [[fallthrough]];
    case 2: x &= 0x0F0F0F0F0F0F0F0Full; x = (x | x >> 4) & 0x00FF00FF00FF00FFull; [[fallthrough]];
    case 3: x &= 0x00FF00FF00FF00FFull; x = (x | x >> 8) & 0x0000FFFF0000FFFFull; [[fallthrough]];
    case 4: x &= 0x0000FFFF0000FFFFull; x = (x | x >> 16) & 0x00000000FFFFFFFFull; [[fallthrough]];
    default: return x & 0xFFFFFFFFull;
  }
}
typedef uint8x16_t V;
template<int U> static inline V cut2(V a, V b) {  // the same for 256 bits
  if constexpr (U == 6) return vreinterpretq_u8_u64(vuzp1q_u64(vreinterpretq_u64_u8(a), vreinterpretq_u64_u8(b)));
  else if constexpr (U == 5) return vreinterpretq_u8_u32(vuzp1q_u32(vreinterpretq_u32_u8(a), vreinterpretq_u32_u8(b)));
  else if constexpr (U == 4) return vreinterpretq_u8_u16(vuzp1q_u16(vreinterpretq_u16_u8(a), vreinterpretq_u16_u8(b)));
  else if constexpr (U == 3) return vuzp1q_u8(a, b);
  else {
    auto nibble = [](V x) {  // into the low four bits of every byte
      if constexpr (U == 0) {
        x = vandq_u8(x, vdupq_n_u8(0x55));
        x = vorrq_u8(x, vshrq_n_u8(x, 1));
      }
      if constexpr (U <= 1) {
        x = vandq_u8(x, vdupq_n_u8(0x33));
        x = vorrq_u8(x, vshrq_n_u8(x, 2));
      }
      return vandq_u8(x, vdupq_n_u8(0x0F));
    };
    return vsliq_n_u8(nibble(vuzp1q_u8(a, b)), nibble(vuzp2q_u8(a, b)), 4);
  }
}
template<int U> static inline V cutAt(const V* a, size_t j) {  // vector j of the cut array
  if constexpr (U >= 7) return a[j + (j & ~((size_t(1) << (U - 7)) - 1))];
  else return cut2<U>(a[2 * j], a[2 * j + 1]);
}
static inline V rev128(V x) {
  x = vrev64q_u8(vrbitq_u8(x));
  return vextq_u8(x, x, 8);
}
// child[h] = cut(e)[half + h] and cut(f)[half - 1 - h]: the sets with the new top place, and the complement in the other array.
// Returns the number of bits.  FIRST: no pair yet, class 1 is empty and its condition always holds.
template<int n, int U, int FIRST> static inline u64 child(const V* e, const V* f, V* o) {
  constexpr size_t H = size_t(1) << (n - 9);
  if constexpr (H == 1) {
    const V x = vandq_u8(cutAt<U>(e, 1), rev128(cutAt<U>(f, 0)));
    o[0] = x;
    return vaddvq_u8(vcntq_u8(x));
  }
  u64 total = 0;
  for (size_t v = 0; v < H;) {
    V acc = vdupq_n_u8(0);
    for (const size_t stop = std::min(H, v + 31); v < stop; v++) {
      V x;
      if constexpr (FIRST == 1) x = cutAt<U>(e, H + v);
      else if constexpr (FIRST == 2) x = rev128(cutAt<U>(f, H - 1 - v));
      else x = vandq_u8(cutAt<U>(e, H + v), rev128(cutAt<U>(f, H - 1 - v)));
      o[v] = x;
      acc = vaddq_u8(acc, vcntq_u8(x));
    }
    total += vaddlvq_u8(acc);
  }
  return total;
}
struct Pairs {
  u8 z[12], u[12];
};
struct Search {
  int K;                    // number of pairs in all (12 on the cube)
  std::vector<V> buf[13][2];
  u64 nodes[13] = {0};
  int sample = 1;           // > 1: only every sample-th node of level 2 is followed (to compare orders)
  u32 tick = 0;
  u8 left[13][24];          // places that are left at each level, the top one last
  Pairs now;
  std::vector<std::pair<Pairs, int>> out;  // pairing, class whose labellings are all unreached
  explicit Search(int k) : K(k) {
    for (int l = 0; l < K; l++) {
      const int n = 2 * (K - l) - 1;
      for (int x = 0; x < 2; x++) buf[l][x].assign(n > 7 ? size_t(1) << (n - 7) : 1, vdupq_n_u8(0));
    }
  }
  // root holds, for every subset A of the places without the top one, whether A + top is unreached (only sizes K-1)
  void run(const std::vector<u64>& root, const u8* places) {
    memcpy(left[0], places, 2 * K);
    out.clear();
    std::fill(nodes, nodes + 13, 0);
    tick = 0;
    const int n = 2 * K - 1;
    NEED(root.size() == (n > 6 ? size_t(1) << (n - 6) : 1), "root size");
    memset(buf[0][0].data(), 0, buf[0][0].size() * 16);
    memcpy(buf[0][0].data(), root.data(), root.size() * 8);
    switch (n) {
      case 23: return step<23>(0);
      case 15: return step<15>(0);
      case 13: return step<13>(0);
      case 11: return step<11>(0);
      case 9: return step<9>(0);
      case 7: return step<7>(0);
      case 5: return step<5>(0);
      case 3: return step<3>(0);
    }
    die("size");
  }
  double work() const {  // vectors handled below level 2
    double w = 0;
    for (int l = 3; l <= K; l++) w += nodes[l] * (4 + (l < 8 ? double(1 << (2 * (8 - l))) : 0.5));
    return w;
  }
  template<int n> bool enter(int k, int u) {
    if (k == 1 && sample > 1 && tick++ % sample) return false;
    const u8* L = left[k];
    now.u[k] = L[u];
    u8* N = left[k + 1];
    memcpy(N, L, u);
    memcpy(N + u, L + u + 1, n - 1 - u);
    return true;
  }
  template<int n, int U> void branch(int k, u64 need) {
    const V *U0 = buf[k][0].data(), *U1 = buf[k][1].data();
    V *c0 = buf[k + 1][0].data(), *c1 = buf[k + 1][1].data();
    nodes[k + 1]++;
    if (n == 2 * K - 1) {
      if (child<n, U, 1>(U0, U0, c0) < need || child<n, U, 2>(U0, U0, c1) < need) return;
    } else if (child<n, U, 0>(U0, k & 1 ? U0 : U1, c0) < need || child<n, U, 0>(U1, k & 1 ? U1 : U0, c1) < need) return;
    if (enter<n>(k, U)) step<n - 2>(k + 1);
  }
  template<int n, int... U> void branches(int k, u64 need, std::integer_sequence<int, U...>) { (branch<n, n - 1 - U>(k, need), ...); }
  template<int n> void step(int k) {  // n = 2 (K - k) - 1 index bits
    const u8* L = left[k];
    now.z[k] = L[n];
    const u64 need = K - k - 3 >= 0 ? 1ull << (K - k - 3) : 0;  // sets of one class, with the top place, in a completion of a child
    if constexpr (n >= 9) branches<n>(k, need, std::make_integer_sequence<int, n>());
    else if constexpr (n > 1) {  // everything fits into one or two words
      constexpr int m = n - 2, h = 1 << m;  // h = half of the 2^(n-1) bits
      constexpr u64 mask = (1ull << h) - 1;
      const u64 *q0 = (const u64*)buf[k][0].data(), *q1 = (const u64*)buf[k][1].data();
      u64 *c0 = (u64*)buf[k + 1][0].data(), *c1 = (u64*)buf[k + 1][1].data();
      auto rev = [&](u64 q) { return __builtin_bitreverse64(q & mask) >> (64 - h); };
      for (int u = n - 1; u >= 0; u--) {
        auto cut = [&](const u64* q) {
          if (n == 7) return u == 6 ? q[0] : squeeze(q[0], u) | squeeze(q[1], u) << 32;
          return squeeze(q[0], u);
        };
        nodes[k + 1]++;
        const u64 s0 = cut(q0);
        if (k == 0) {
          c0[0] = s0 >> h & mask;
          c1[0] = rev(s0);
        } else {
          const u64 s1 = cut(q1);
          c0[0] = s0 >> h & mask & rev(k & 1 ? s0 : s1);
          c1[0] = s1 >> h & mask & rev(k & 1 ? s1 : s0);
        }
        const u64 a = __builtin_popcountll(c0[0]), b = __builtin_popcountll(c1[0]);
        if (m == 1 ? a + b == 0 : a < need || b < need) continue;  // before the last pair one class is enough
        if (enter<n>(k, u)) step<n - 2>(k + 1);
      }
    } else {  // the last pair {z, u}: the only half-size set with the top place is {z}, index 0
      now.u[k] = L[0];
      nodes[k + 1]++;
      // class x also needs U_{1-x}({u}) = U_{1-x+k}({z}), which is the same condition when k is odd (always on the cube)
      bool b[2] = {(vgetq_lane_u8(buf[k][0][0], 0) & 1) != 0, (vgetq_lane_u8(buf[k][1][0], 0) & 1) != 0};
      if (k % 2 == 0) b[0] = b[1] = b[0] && b[1];
      for (int x = 0; x < 2; x++)
        if (b[x]) out.push_back({now, x});
    }
  }
};
// parity of (home[i] -> s_i, its partner -> t_i) for the pairs (s_i, t_i)
struct Homes {
  u8 lo[12], hi[12];
  explicit Homes(const Geo& G) {
    int k = 0;
    for (int i = 0; i < 24; i++)
      if (G.LOW >> i & 1) lo[k] = i, hi[k++] = G.partner[i];
  }
  int sign(const u8* s, const u8* t) const {
    u8 p[24];
    for (int i = 0; i < 12; i++) p[lo[i]] = s[i], p[hi[i]] = t[i];
    return oddPerm(p, 24);
  }
};
typedef std::array<u8, 24> Mate;  // partner of every place
static Mate mateOf(const Pairs& a) {
  Mate m;
  for (int i = 0; i < 12; i++) m[a.z[i]] = a.u[i], m[a.u[i]] = a.z[i];
  return m;
}
static std::vector<u32> legalSets(const Homes& H, const Mate& m, int p) {  // straight from the definition
  u8 s[12], t[12];
  int k = 0;
  for (int i = 0; i < 24; i++)
    if (m[i] > i) s[k] = i, t[k++] = m[i];
  NEED(k == 12, "not a pairing");
  std::vector<u32> v;
  for (u32 f = 0; f < 4096; f++) {
    u8 a[12], b[12];
    u32 S = 0;
    for (int i = 0; i < 12; i++) {
      a[i] = f >> i & 1 ? t[i] : s[i];
      b[i] = f >> i & 1 ? s[i] : t[i];
      S |= 1u << a[i];
    }
    if (H.sign(a, b) == p) v.push_back(S);
  }
  NEED(v.size() == 2048, "%zu legal labellings", v.size());
  return v;
}

//---------------------------------------------------------------------------------------------- the cases
struct Case {
  u32 Q, B, C;
  int p;
};
struct Ending {
  int m, r;
  Perm h;
};
struct Cases {
  const Geo& G;
  std::vector<Case> v;
  std::vector<SetMap> sx;
  std::set<std::pair<u32, u32>> goal, before;
  // smallest image under the 48 symmetries of the cube, the exchange of B and F and the exchange of the U/D and R/L colours
  std::array<u32, 3> least(u32 Q, u32 B, u32 C, int* g = nullptr) const {
    std::array<u32, 3> best{~0u, 0, 0};
    for (int s = 0; s < 48; s++) {
      const u32 q = sx[s](Q), b = sx[s](B), c = sx[s](C);
      const std::array<u32, 3> t{q, std::min(b, q ^ b), std::min(c, 0xFFFFFF ^ q ^ c)};
      if (t < best) {
        best = t;
        if (g) *g = s;
      }
    }
    return best;
  }
  explicit Cases(const Geo& g) : G(g) {
    for (auto& s : G.sym) sx.push_back(SetMap(s.x));
    for (int r : G.rot)
      for (u32 b : G.P12) goal.insert({sx[r](G.FB), sx[r](b)});
    for (auto& q : goal)
      for (auto& m : G.mp) before.insert({Geo::img(m.x, q.first), Geo::img(m.x, q.second)});  // moves come with their inverses
    for (auto& q : goal) before.erase(q);
    // every (Q, B, C), all 102 x 12,870 of them, is mapped to its class; nothing is assumed about orbits
    std::map<std::array<u32, 3>, u32> cl;
    std::vector<u32> sub;
    for (u32 z = 0; z < 65536; z++)
      if (__builtin_popcount(z) == 8) sub.push_back(z);
    std::vector<std::pair<u32, u32>> bf(before.begin(), before.end());
    std::vector<std::vector<std::array<u32, 3>>> part(bf.size());
    par(bf.size(), 1, [&](size_t a, size_t b, int) {
      for (size_t i = a; i < b; i++)
        for (u32 z : sub) {
          u32 rest = 0xFFFFFF ^ bf[i].first, c = 0;
          for (int k = 0; rest; rest &= rest - 1, k++)
            if (z >> k & 1) c |= rest & -rest;
          part[i].push_back(least(bf[i].first, bf[i].second, c));
        }
    });
    u64 n = 0;
    for (auto& x : part)
      for (auto& t : x) cl[t]++, n++;
    NEED(goal.size() == 36 && before.size() == 102 && n == 102 * 12870, "stage 1 neighbourhood");
    for (auto& t : cl)
      for (int p = 0; p < 2; p++) v.push_back({t.first[0], t.first[1], t.first[2], p});
  }
  std::vector<Ending> endings(u32 Q, u32 B, std::vector<Ending>* every = nullptr) const {
    std::map<Perm, Ending> e;
    for (size_t m = 0; m < G.mp.size(); m++)
      for (int r : G.rot) {
        const Perm h = then(G.mp[m], G.sym[r]);
        if (Geo::img(h.x, Q) != G.FB || !G.isP12(Geo::img(h.x, B))) continue;
        if (every) every->push_back({(int)m, r, h});
        Perm k = h;
        for (int f : G.frame8) k = std::min(k, then(h, G.sym[f]));
        e.emplace(k, Ending{(int)m, r, h});
      }
    std::vector<Ending> o;
    for (auto& x : e) o.push_back(x.second);
    return o;
  }
};
//---------------------------------------------------------------------------------------------- the reached labellings of a case
// exchanges bits i < j of the index of an array of 2^24 bits
static void swapIndex(std::vector<u64>& a, int i, int j) {
  static const u64 ZERO[6] = {0x5555555555555555ull, 0x3333333333333333ull, 0x0F0F0F0F0F0F0F0Full, 0x00FF00FF00FF00FFull, 0x0000FFFF0000FFFFull, 0x00000000FFFFFFFFull};
  const size_t n = a.size();
  if (i > j) std::swap(i, j);
  if (i == j) return;
  if (j < 6) {
    const int d = (1 << j) - (1 << i);
    const u64 m = ~ZERO[i] & ZERO[j];  // index bit i = 1, j = 0
    for (size_t w = 0; w < n; w++) {
      const u64 t = (a[w] >> d ^ a[w]) & m;
      a[w] ^= t ^ t << d;
    }
  } else if (i < 6) {
    const int d = 1 << i;
    const size_t b = size_t(1) << (j - 6);
    for (size_t w = 0; w < n; w += 2 * b)
      for (size_t k = w; k < w + b; k++) {
        const u64 t = (a[k] >> d ^ a[k + b]) & ZERO[i];
        a[k + b] ^= t;
        a[k] ^= t << d;
      }
  } else {
    const size_t b = size_t(1) << (i - 6), c = size_t(1) << (j - 6);
    for (size_t w = 0; w < n; w += 2 * c)
      for (size_t k = w; k < w + c; k += 2 * b)
        for (size_t l = 0; l < b; l++) std::swap(a[k + b + l], a[k + c + l]);
  }
}
typedef std::array<u8, 24> Order;
struct Reach {
  const S2Model& M;
  const StartTable& T;
  std::vector<u32> sets, cl;  // the 12-sets that hold place 23, and their class entries
  Reach(const S2Model& m, const StartTable& t) : M(m), T(t) {
    for (u32 s = 1u << 23; s < 1u << 24; s++)
      if (__builtin_popcount(s) == 12) sets.push_back(s), cl.push_back(M.cls[s]);
  }
  // bit S (a set of 12 places, in terms of the position P) = "no ending brings the labelling S within the depth of the table"; returns the number reached
  u64 unreached(const Case& c, const std::vector<Ending>& E, std::vector<u64>& r, size_t every = 1) const {
    r.assign(1 << 18, 0);
    for (auto& e : E) {
      const u32 C = Geo::img(e.h.x, c.C), F = Geo::img(e.h.x, c.B);
      const int p = c.p ^ oddPerm(e.h.w, 24);
      const u64* col[16];
      for (int g = 0; g < 16; g++) {
        const int i = M.is12[M.fOf(Geo::img(M.sy[g].x, F))];
        NEED(i >= 0, "pattern");
        col[g] = T.column(StartTable::col(i, p, M.cOf(Geo::img(M.sy[g].x, C))));
      }
      const SetMap back(inverse(e.h).w);
      for (size_t i = 0; i < sets.size(); i += every) {
        const u32 k = cl[i], row = k >> 4;
        if (!(col[k & 15][row >> 6] >> (row & 63) & 1)) continue;
        const u32 S = back(sets[i]);
        r[S >> 6] |= 1ull << (S & 63);
      }
    }
    // the complement of a reached set is reached; then turn "reached" into "unreached" among the sets of 12 places
    static const std::array<u64, 7> SZ = [] {
      std::array<u64, 7> a{};
      for (int i = 0; i < 64; i++) a[__builtin_popcount(i)] |= 1ull << i;
      return a;
    }();
    u64 n = 0;
    const size_t W = r.size();
    for (size_t w = 0; w < W / 2; w++) {
      const u64 a = r[w] | __builtin_bitreverse64(r[W - 1 - w]);
      const int c0 = 12 - __builtin_popcountll(w), c1 = 12 - __builtin_popcountll(W - 1 - w);
      n += 2 * __builtin_popcountll(a);
      r[w] = (c0 >= 0 && c0 <= 6 ? SZ[c0] : 0) & ~a;
      r[W - 1 - w] = (c1 >= 0 && c1 <= 6 ? SZ[c1] : 0) & ~__builtin_bitreverse64(a);
    }
    return n;
  }
  // the root of the search for an order of the places (order[23] = top place): the sets that hold the top place, in terms of the order
  static void root(std::vector<u64> r, const Order& o, std::vector<u64>& bits) {
    std::array<int, 24> at;  // at[i] = place whose membership is index bit i now
    for (int i = 0; i < 24; i++) at[i] = i;
    for (int i = 0; i < 24; i++)
      if (at[i] != o[i]) {
        const int j = std::find(at.begin(), at.end(), (int)o[i]) - at.begin();
        swapIndex(r, i, j);
        std::swap(at[i], at[j]);
      }
    bits.assign(r.begin() + (1 << 17), r.end());
  }
  bool reached(const Case& c, const Ending& e, u32 S) const {  // one labelling, one ending, by the plain look-up
    return T.has(M, Geo::img(e.h.w, S), Geo::img(e.h.x, c.C), Geo::img(e.h.x, c.B), c.p ^ oddPerm(e.h.w, 24));
  }
};
// a random order of the places; every second one keeps the places together that an ending takes to LOW
static Order someOrder(const Geo& G, const std::vector<Ending>& E, std::mt19937& g, int t) {
  Order o;
  for (int i = 0; i < 24; i++) o[i] = i;
  std::shuffle(o.begin(), o.end(), g);
  if (t & 1) {
    const auto& h = E[t / 4 % E.size()].h;
    std::stable_partition(o.begin(), o.end(), [&](int i) { return (G.LOW >> h.w[i] & 1) == (t >> 1 & 1); });
  }
  return o;
}

//---------------------------------------------------------------------------------------------- tests
static void allMatchings(int n, std::vector<int>& mate, std::vector<std::vector<int>>& out) {
  int a = 0;
  while (a < n && mate[a] >= 0) a++;
  if (a == n) {
    out.push_back(mate);
    return;
  }
  for (int b = a + 1; b < n; b++)
    if (mate[b] < 0) {
      mate[a] = b, mate[b] = a;
      allMatchings(n, mate, out);
      mate[a] = mate[b] = -1;
    }
}
static int test(const std::string& part) {  // small (4..12 places), 14, 16, planted: independent parts
  std::mt19937_64 rng(5 + part.size() + part[1]);
  u64 cases = 0, found = 0;
  const int k0 = part == "small" ? 2 : part == "14" ? 7 : part == "16" ? 8 : 9, k1 = part == "small" ? 6 : k0;
  for (int K = k0; K <= k1 && K < 9; K++) {
    const int n = 2 * K;
    std::vector<std::vector<int>> all;
    std::vector<int> mate(n, -1);
    allMatchings(n, mate, all);
    const int rounds = K <= 4 ? 400 : K <= 6 ? 120 : K == 7 ? 24 : 4;
    for (int z = 0; z < rounds; z++) {
      // reached sets: random, closed under the complement, with a share between nearly none and most of them; clusters around random sets
      std::vector<bool> reach(1u << n, false);
      const u32 full = (1u << n) - 1;
      const double q = pow(10, -3.5 * ((rng() >> 11) * 0x1p-53));
      u32 centre = 0;
      while (__builtin_popcount(centre) < K) centre |= 1u << rng() % n;
      for (u32 s = 0; s <= full; s++)
        if (__builtin_popcount(s) == K) {
          const int far = std::min(__builtin_popcount(s & ~centre), __builtin_popcount(~s & full & ~centre));
          const double pr = z % 2 ? q : std::min(1.0, 4 * q * pow(0.4, far));
          if ((rng() >> 11) * 0x1p-53 < pr / 2) reach[s] = reach[full ^ s] = true;
        }
      if (z % 3 == 0) {  // plant one matching, one class
        const auto& m = all[rng() % all.size()];
        const int x = rng() & 1;
        for (u32 f = 0; f < 1u << K; f++) {
          u32 s = 0;
          int k = 0;
          for (int a = 0; a < n; a++)
            if (m[a] > a) s |= 1u << (f >> k & 1 ? m[a] : a), k++;
          if ((__builtin_popcount(f) & 1) == x) reach[s] = reach[full ^ s] = false;
        }
      }
      u8 places[24];
      for (int i = 0; i < n; i++) places[i] = i;
      std::shuffle(places, places + n, rng);
      std::vector<u64> root(n - 1 > 6 ? 1u << (n - 7) : 1, 0);
      for (u32 A = 0; A < 1u << (n - 1); A++)
        if (__builtin_popcount(A) == K - 1) {
          u32 s = 1u << places[n - 1];
          for (int i = 0; i < n - 1; i++)
            if (A >> i & 1) s |= 1u << places[i];
          if (!reach[s]) root[A >> 6] |= 1ull << (A & 63);
        }
      Search S(K);
      S.run(root, places);
      // brute force: for every matching and class of labellings (parity of the number of larger places chosen)
      std::set<std::pair<std::vector<int>, int>> want, got;
      for (auto& m : all) {
        bool ok[2] = {true, true};
        for (u32 f = 0; f < 1u << K && (ok[0] || ok[1]); f++) {
          u32 s = 0;
          int k = 0;
          for (int a = 0; a < n; a++)
            if (m[a] > a) s |= 1u << (f >> k & 1 ? m[a] : a), k++;
          if (reach[s]) ok[__builtin_popcount(f) & 1] = false;
        }
        for (int x = 0; x < 2; x++)
          if (ok[x]) want.insert({m, x});
      }
      for (auto& r : S.out) {
        std::vector<int> m(n);
        int larger = 0;  // the search counts from the tops z; the brute force from the smaller places
        for (int i = 0; i < K; i++) m[r.first.z[i]] = r.first.u[i], m[r.first.u[i]] = r.first.z[i], larger += r.first.z[i] > r.first.u[i];
        NEED(got.insert({m, (r.second + larger) & 1}).second, "a matching is found twice");
      }
      NEED(want == got, "K = %d, round %d: the search finds %zu, brute force %zu", K, z, got.size(), want.size());
      cases++;
      found += want.size();
    }
    printf("%2d places: %d random sets of reached labellings, same answer as trying all %zu matchings  [%.0f s]\n", n, rounds, all.size(), now());
  }
  if (part != "planted") {
    printf("RESULT test %s: %llu tests, %llu bad (matching, class) pairs in all, each found exactly once\n", part.c_str(), cases, found);
    return 0;
  }
  // planted pairings on 24 places: everything is reached except the legal labellings of five random pairings
  const Geo G;
  const Homes H(G);
  int planted = 0;
  for (int z = 0; z < 20; z++) {
    std::vector<bool> un(1 << 24, false);
    std::set<Mate> want;
    const int p = z & 1;
    for (int i = 0; i < 5; i++) {
      u8 o[24];
      for (int j = 0; j < 24; j++) o[j] = j;
      std::shuffle(o, o + 24, rng);
      Pairs a;
      for (int j = 0; j < 12; j++) a.z[j] = o[2 * j], a.u[j] = o[2 * j + 1];
      const Mate m = mateOf(a);
      want.insert(m);
      for (u32 S : legalSets(H, m, p)) un[S] = true;
    }
    u8 places[24];
    for (int i = 0; i < 24; i++) places[i] = i;
    std::shuffle(places, places + 24, rng);
    std::vector<u64> root(1 << 17, 0);
    for (u32 A = 0; A < 1u << 23; A++)
      if (__builtin_popcount(A) == 11) {
        u32 s = 1u << places[23];
        for (u32 v = A; v; v &= v - 1) s |= 1u << places[__builtin_ctz(v)];
        if (un[s]) root[A >> 6] |= 1ull << (A & 63);
      }
    Search S(12);
    S.run(root, places);
    std::set<Mate> got;
    for (auto& r : S.out)
      if ((H.sign(r.first.z, r.first.u) ^ p) == r.second) got.insert(mateOf(r.first));
    for (auto& m : want) NEED(got.count(m), "a planted pairing is not found");
    NEED(got.size() == want.size(), "a pairing that was not planted is found");
    planted += want.size();
  }
  printf("24 places: %d planted pairings, all found and no others  [%.0f s]\n", planted, now());
  printf("RESULT test planted: right\n");
  return 0;
}

int main(int ac, char** av) {
  guard(2.0, 6);
  NEED(ac >= 2, "usage: see the head of the file");
  const std::string mode = av[1];
  if (mode == "test") return test(ac > 2 ? av[2] : "small");
  const Geo G;
  const Cases P(G);
  {
    std::set<int> n, every;
    for (auto& b : P.before) {
      std::vector<Ending> e;
      n.insert(P.endings(b.first, b.second, &e).size());
      every.insert(e.size());
    }
    printf("%zu places-and-patterns one block turn before the %zu goals of stage 1; %zu cases; endings of each: %d (%d with all turns that keep the F/B axis)\n",
           P.before.size(), P.goal.size(), P.v.size(), *n.begin(), *every.begin());
    NEED(n.size() == 1 && every.size() == 1, "numbers of endings differ");
  }
  if (mode == "cases") {
    for (size_t i = 0; i < P.v.size(); i++) printf("%zu  %u %u %u %d\n", i, P.v[i].C, P.v[i].B, P.v[i].Q, P.v[i].p);
    return 0;
  }
  if (mode == "cover") {  // every start of stage 2 (C, F, p) with the cube held as it is: no choice of an ending, only of the labelling
    NEED(ac == 4, "usage: see the head of the file");
    const S2Model M(G);
    const Homes H(G);
    StartTable T;
    T.load(M, std::string(av[2]) + "/start" + av[3] + ".bin");
    const Reach R(M, T);
    std::map<std::array<u32, 3>, u64> cl;  // smallest image under the 16 symmetries and the exchanges of the colours -> number of starts
    std::vector<SetMap> sx;
    for (int g : G.frame16) sx.push_back(SetMap(G.sym[g].x));
    std::vector<u32> cs;
    for (u32 c = 0; c < 65536; c++)
      if (__builtin_popcount(c) == 8) cs.push_back(c);
    for (u32 b : G.P12)
      for (u32 c : cs) {
        std::array<u32, 3> best{~0u, 0, 0};
        for (auto& g : sx) {
          const u32 f = g(b), d = g(c);
          best = std::min(best, {std::min(f, G.FB ^ f), std::min(d, 0xFFFFu ^ d), 0});
        }
        for (u32 q = 0; q < 2; q++) best[2] = q, cl[best]++;
      }
    std::vector<std::pair<std::array<u32, 3>, u64>> job(cl.begin(), cl.end());
    std::vector<Ending> E{{-1, -1, identity()}};
    std::atomic<u64> starts{0}, openCl{0}, openM{0};
    std::vector<double> share(NT, 1);
    par(job.size(), 4, [&](size_t a, size_t b, int th) {
      std::vector<u64> un, bits;
      Search S(12);
      for (size_t i = a; i < b; i++) {
        const Case c{G.FB, job[i].first[0], job[i].first[1], (int)job[i].first[2]};
        share[th] = std::min(share[th], R.unreached(c, E, un) / 2704156.0);
        Order o;
        for (int j = 0; j < 24; j++) o[j] = j;
        R.root(un, o, bits);
        if (atoi(av[3]) < 9) S.sample = 1;
        S.run(bits, o.data());
        u64 n = 0;
        for (auto& r : S.out) n += (H.sign(r.first.z, r.first.u) ^ c.p) == r.second;
        openM += n, openCl += n > 0, starts += job[i].second;
      }
    });
    printf("%zu classes of (C, F, p) stand for %llu starts; the smallest share of labellings within %s is %.3f%%\n", job.size(), (u64)starts, av[3],
           100 * *std::min_element(share.begin(), share.end()));
    printf("RESULT bad cover: within %s moves: %llu classes with a pairing that has no legal labelling, %llu such pairings  [%.0f s, peak %.2f GB]\n", av[3], (u64)openCl,
           (u64)openM, now(), memPeak / 1e9);
    return 0;
  }
  if (mode == "sym") {
    NEED(ac == 6, "usage: see the head of the file");
    const S2Model M(G);
    const Homes H(G);
    StartTable T;
    T.load(M, std::string(av[2]) + "/start8.bin");
    const Reach R(M, T);
    std::vector<std::array<int, 29>> list;
    FILE* f = fopen(av[3], "r");
    NEED(f, "cannot read %s", av[3]);
    for (std::array<int, 29> v;;) {
      int i = 0;
      while (i < 29 && fscanf(f, "%d", &v[i]) == 1) i++;
      if (i < 29) break;
      list.push_back(v);
    }
    fclose(f);
    const int N = atoi(av[4]);
    std::atomic<u64> diff{0}, notBad{0}, moved{0}, sum{0};
    par(2 * N, 1, [&](size_t i, size_t, int) {
      std::mt19937_64 g(atoll(av[5]) * 1000003 + i);
      Case c;
      Mate m;
      if (i % 2) {  // a random position
        c = P.v[g() % P.v.size()];
        u8 o[24];
        for (int j = 0; j < 24; j++) o[j] = j;
        std::shuffle(o, o + 24, g);
        for (int j = 0; j < 24; j += 2) m[o[j]] = o[j + 1], m[o[j + 1]] = o[j];
      } else {
        const auto& v = list[g() % list.size()];
        c = {(u32)v[3], (u32)v[2], (u32)v[1], v[4]};
        for (int j = 5; j < 29; j += 2) m[v[j]] = v[j + 1], m[v[j + 1]] = v[j];
      }
      auto within = [&](const Case& q, const Mate& t) {
        const std::vector<Ending> E = P.endings(q.Q, q.B);
        int n = 0;
        for (u32 S : legalSets(H, t, q.p))
          for (auto& e : E)
            if (R.reached(q, e, S)) {
              n++;
              break;
            }
        return n;
      };
      const Perm& s = G.sym[g() % 48];
      Case d{Geo::img(s.x, c.Q), Geo::img(s.x, c.B), Geo::img(s.x, c.C), c.p};
      if (g() & 1) d.B ^= d.Q;
      if (g() & 1) d.C ^= 0xFFFFFF ^ d.Q;
      Mate t;
      for (int j = 0; j < 24; j++) t[s.w[j]] = s.w[m[j]];
      const int a = within(c, m), b = within(d, t);
      diff += a != b;
      if (i % 2 == 0) notBad += a != 0 || b != 0;
      moved += d.Q != c.Q || d.B != c.B || d.C != c.C;
      sum += a;
    });
    printf("RESULT bad sym: %d listed and %d random positions; %llu of them really moved; %llu numbers of labellings within 8 differ; %llu listed ones not bad; "
           "the random ones have %.0f of 2,048 labellings within 8 on average  [%.0f s]\n", N, N, (u64)moved, (u64)diff, (u64)notBad, (double)sum / N, now());
    return diff || notBad;
  }
  NEED((mode == "list" && ac == 6) || (mode == "case" && ac == 5), "usage: see the head of the file");
  const S2Model M(G);
  const Homes H(G);
  StartTable T;
  T.load(M, std::string(av[2]) + "/start8.bin");
  const Reach R(M, T);
  std::vector<int> jobs;
  if (mode == "case") jobs.push_back(atoi(av[4]));
  else
    for (size_t i = atoi(av[4]); i < P.v.size(); i += atoi(av[5])) jobs.push_back(i);
  const u32 seed = getenv("R_SEED") ? atoi(getenv("R_SEED")) : 1;
  FILE* out = fopen((std::string(av[3]) + ".tmp").c_str(), "w");
  NEED(out, "cannot write %s", av[3]);
  printf("%zu cases to do, %d threads  [%.0f s, %.2f GB]\n", jobs.size(), NT, now(), memNow() / 1e9);
  // the cases with the smallest share of reached labellings take longest: they go first
  std::vector<double> share(jobs.size());
  par(jobs.size(), 1, [&](size_t a, size_t b, int) {
    std::vector<u64> bits;
    for (size_t i = a; i < b; i++) share[i] = R.unreached(P.v[jobs[i]], P.endings(P.v[jobs[i]].Q, P.v[jobs[i]].B), bits, 61) / 2704156.0 * 61 / 6;
  });
  std::vector<int> ord(jobs.size());
  std::iota(ord.begin(), ord.end(), 0);
  std::sort(ord.begin(), ord.end(), [&](int a, int b) { return share[a] < share[b]; });
  printf("cases are in the order of their estimated difficulty  [%.0f s]\n", now());
  std::mutex mu;
  u64 total = 0, badCases = 0, nodes = 0;
  size_t done = 0;
  double say = now() + 30;
  par(jobs.size(), 1, [&](size_t a, size_t b, int) {
    std::vector<u64> bits, un;
    Search S(12);
    for (size_t i = a; i < b; i++) {
      const int k = jobs[ord[i]];
      const Case& c = P.v[k];
      const std::vector<Ending> E = P.endings(c.Q, c.B);
      const double t0 = now();
      share[ord[i]] = R.unreached(c, E, un) / 2704156.0;
      // a few orders of the places are tried on a sample of the tree; the order changes the time only, not the result
      std::mt19937 g(seed * 7919 + k);
      Order o{};
      double best = 1e300;
      const double sh = share[ord[i]];
      const int tries = sh < 0.15 ? 12 : sh < 0.6 ? 4 : 2;
      for (int t = 0; t < tries; t++) {
        const Order x = someOrder(G, E, g, t);
        R.root(un, x, bits);
        S.sample = sh < 0.15 ? 120 : 48;
        S.run(bits, x.data());
        if (S.work() < best) best = S.work(), o = x;
      }
      R.root(un, o, bits);
      S.sample = 1;
      S.run(bits, o.data());
      std::vector<Mate> bad;
      for (auto& r : S.out)
        if ((H.sign(r.first.z, r.first.u) ^ c.p) == r.second) bad.push_back(mateOf(r.first));
      std::sort(bad.begin(), bad.end());
      NEED(std::adjacent_find(bad.begin(), bad.end()) == bad.end(), "a pairing is found twice");
      // every hit once more from the definition: 2,048 legal labellings x all endings, by plain look-ups
      const size_t stepTest = bad.size() > 2000 ? bad.size() / 2000 : 1;
      for (size_t j = 0; j < bad.size(); j += stepTest)
        for (u32 s : legalSets(H, bad[j], c.p))
          for (auto& e : E) NEED(!R.reached(c, e, s), "case %d: a listed pairing has a labelling within 8", k);
      u64 n = 0;
      for (u64 x : S.nodes) n += x;
      std::lock_guard<std::mutex> l(mu);
      for (auto& m : bad) {
        fprintf(out, "%d  %u %u %u %d ", k, c.C, c.B, c.Q, c.p);
        for (int j = 0; j < 24; j++)
          if (m[j] > j) fprintf(out, " %d %d", j, m[j]);
        fprintf(out, "\n");
      }
      total += bad.size();
      badCases += !bad.empty();
      nodes += n;
      done++;
      if (!bad.empty() || jobs.size() == 1)
        printf("  case %d (C %06x B %06x Q %06x p %d): %.4f%% reached, %zu bad pairings  (%.3g nodes, %.1f s)\n", k, c.C, c.B, c.Q, c.p, 100 * share[ord[i]],
               bad.size(), (double)n, now() - t0);
      if (jobs.size() == 1) {
        printf("    nodes by level:");
        for (u64 x : S.nodes) printf(" %llu", x);
        printf("\n");
      }
      if (now() > say) {
        say = now() + 30;
        printf("  %zu of %zu cases; %llu bad pairings in %llu cases  [%.0f s, %.2f GB]\n", done, jobs.size(), total, badCases, now(), memNow() / 1e9);
      }
    }
  });
  NEED(!fclose(out) && !rename((std::string(av[3]) + ".tmp").c_str(), av[3]), "cannot write %s", av[3]);
  printf("RESULT bad: %zu cases, %llu with bad pairings, %llu bad pairings in all; %.3g nodes  [%.0f s, peak %.2f GB]\n", jobs.size(), badCases, total,
         (double)nodes, now(), memPeak / 1e9);
}
