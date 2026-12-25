// model.h -- merged stage 3 of the 4x4x4, built from 3D coordinates only (up4.h and merged_stage3.cpp are not used).
//
// Axes: x = L(-3)..R(+3), y = D(-3)..U(+3), z = B(-3)..F(+3).
// STATE = (pi, c).
//   pi : low edge slot -> high edge slot.  After stage 2 the 24 wing positions split into two orbits of the move set (12 "low", 12 "high");
//        pi(k) is the high slot that holds the partner of the wing in low slot k.  pi is even (12!/2 of them).
//   c  = (u, r, f, b): which U/D centre spots are D-coloured (70), which R/L spots are L-coloured (70), which F/B spots are B-coloured
//        (12 patterns, the orbit of the solved one) and b = sgn(low wings) xor sgn(corners).
// TRANSFORM (A, B, inv): pi' = A . pi . B  or  A . pi^-1 . B, where (A . pi . B)(i) = A[pi[B[i]]].
//   A move with low permutation L and high permutation H is (H, L^-1, 0).  A symmetry that swaps low and high has inv = 1.
#pragma once
#include <unistd.h>
#include <algorithm>
#include <array>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <vector>
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef std::array<int, 3> V3;
typedef std::array<u8, 12> P12;

[[noreturn]] static void die(const char* f, ...) {
  va_list a;
  va_start(a, f);
  fflush(stdout);
  printf("FATAL: ");
  vprintf(f, a);
  printf("\n");
  fflush(stdout);
  va_end(a);
  _exit(1);
}
#define CHECK(x, ...)            \
  do {                           \
    if (!(x)) die(__VA_ARGS__);  \
  } while (0)

static V3 rotv(V3 v, int ax, int t) {  // t quarter turns about axis ax
  int a = (ax + 1) % 3, b = (ax + 2) % 3;
  for (int k = 0; k < (t & 3); k++) {
    int va = v[a], vb = v[b];
    v[a] = -vb;
    v[b] = va;
  }
  return v;
}
static int nThree(const V3& p) { return (abs(p[0]) == 3) + (abs(p[1]) == 3) + (abs(p[2]) == 3); }

struct Block {  // a turn of the adjacent layers i..j (0..3 from the negative side) about axis ax by t quarter turns
  int ax, i, j, t;
  V3 operator()(const V3& p) const {
    int l = (p[ax] + 3) / 2;
    return l >= i && l <= j ? rotv(p, ax, t) : p;
  }
};
static bool isH2(const Block& m) { return m.t == 2 || (m.i == m.j && (m.i == 0 || m.i == 3) && m.ax != 2); }
static int costOf(const Block& m, int met) {  // 0 SSTM, 1 OBTM, 2 BTM
  if (met == 0) return m.j - m.i + 1;
  if (met == 1) return m.i == 0 || m.j == 3 ? 1 : 2;
  return 1;
}

template<class Vec> static int parityOf(const Vec& p) {
  int s = 0;
  for (size_t i = 0; i < p.size(); i++)
    for (size_t j = 0; j < i; j++) s ^= p[j] > p[i];
  return s;
}
static P12 idP() {
  P12 r;
  for (int i = 0; i < 12; i++) r[i] = i;
  return r;
}
static P12 mulP(const P12& a, const P12& b) {  // (a . b)(i) = a[b[i]]
  P12 r;
  for (int i = 0; i < 12; i++) r[i] = a[b[i]];
  return r;
}
static P12 invP(const P12& a) {
  P12 r;
  for (int i = 0; i < 12; i++) r[a[i]] = i;
  return r;
}
struct Tr {
  P12 A, B;
  int inv;
  bool operator<(const Tr& o) const { return inv != o.inv ? inv < o.inv : A != o.A ? A < o.A : B < o.B; }
  bool operator==(const Tr& o) const { return inv == o.inv && A == o.A && B == o.B; }
};
static P12 applyT(const Tr& t, const P12& pi) { return t.inv ? mulP(t.A, mulP(invP(pi), t.B)) : mulP(t.A, mulP(pi, t.B)); }
static Tr composeT(const Tr& t2, const Tr& t1) {  // first t1, then t2
  if (!t2.inv) return Tr{mulP(t2.A, t1.A), mulP(t1.B, t2.B), t1.inv};
  return Tr{mulP(t2.A, invP(t1.B)), mulP(invP(t1.A), t2.B), 1 - t1.inv};
}
static Tr invertT(const Tr& t) {  // pi' = A pi B -> pi = A^-1 pi' B^-1 ;  pi' = A pi^-1 B -> pi = B pi'^-1 A
  if (!t.inv) return Tr{invP(t.A), invP(t.B), 0};
  return Tr{t.B, t.A, 1};
}
static const Tr IDT = {{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, 0};

static const int NC = 70 * 70 * 12 * 2;  // 117,600 centre configurations
static const u64 NPI = 239500800ull;     // 12!/2
static const u64 ALL_STATES = 28165294080000ull;

struct Move {
  std::string name;
  int ax, cost;
  Tr t;
  std::vector<u32> c;  // configuration -> configuration
  std::array<u8, 24> sp;  // centre spot (8 * axis + number) -> centre spot
  int pb;                 // change of the parity bit
};
struct Sym {
  Tr t;
  std::array<u8, 24> sp;
  std::vector<u32> c;
  int M[3][3];
  int flip[3];
  bool swapAxes;  // exchanges the U/D and R/L axes
};

struct Model {
  // edge slots: 0-3 = FL FR BL BR (E), 4-7 = UF UL UB UR (T), 8-11 = DF DL DB DR (B)
  V3 lowPos[12], highPos[12];
  std::map<V3, int> iLow, iHigh, iC[3], iCorner;
  std::vector<V3> spots[3];  // centre spots of the axes y (U/D), x (R/L), z (F/B)
  std::vector<int> pat70, idx70, patF, idxF;
  int solvedMask[3];
  std::vector<Move> moves;   // the moves used by the search, cost 1 each
  std::vector<Move> heavy;   // moves of H2 with cost 2 in this metric (they follow from the others, checked in plain.cpp)
  std::vector<Sym> sym;      // 64
  std::vector<u32> goals;    // 4 configurations (pi = identity)
  int met;

  static u32 cid(int u, int r, int f, int b) { return ((u * 70 + r) * 12 + f) * 2 + b; }
  static int mapMask(const std::vector<int>& mp, int m) {
    int o = 0;
    for (int i = 0; i < 8; i++)
      if (m >> i & 1) o |= 1 << mp[i];
    return o;
  }
  template<class F> Move mk(std::string name, int ax, int cost, F f) const {
    Move o;
    o.name = name;
    o.ax = ax;
    o.cost = cost;
    P12 L, H;
    for (int k = 0; k < 12; k++) {
      auto a = iLow.find(f(lowPos[k]));
      auto b = iHigh.find(f(highPos[k]));
      CHECK(a != iLow.end() && b != iHigh.end(), "move %s mixes the wing classes", name.c_str());
      L[k] = a->second;
      H[k] = b->second;
    }
    CHECK(parityOf(L) == parityOf(H), "move %s: pi would not stay even", name.c_str());
    o.t = Tr{H, invP(L), 0};
    std::vector<int> cp(8), sp[3];
    for (auto& e : iCorner) cp[e.second] = iCorner.at(f(e.first));
    for (int a = 0; a < 3; a++) {
      sp[a].resize(8);
      for (int i = 0; i < 8; i++) sp[a][i] = iC[a].at(f(spots[a][i]));
    }
    int pb = parityOf(L) ^ parityOf(cp);
    o.pb = pb;
    for (int a = 0; a < 3; a++)
      for (int i = 0; i < 8; i++) o.sp[a * 8 + i] = a * 8 + sp[a][i];
    o.c.resize(NC);
    for (int u = 0; u < 70; u++)
      for (int r = 0; r < 70; r++)
        for (int q = 0; q < 12; q++) {
          int u2 = idx70[mapMask(sp[0], pat70[u])], r2 = idx70[mapMask(sp[1], pat70[r])], q2 = idxF[mapMask(sp[2], patF[q])];
          CHECK(q2 >= 0, "F/B pattern leaves its orbit");
          for (int b = 0; b < 2; b++) o.c[cid(u, r, q, b)] = cid(u2, r2, q2, b ^ pb);
        }
    return o;
  }
  // compounds: also use R L', R' L, U D', U' D at cost 1 (only for the extra BTM run with 33 moves)
  explicit Model(int metric, bool compounds = false) : met(metric) {
    const int CO[4] = {-3, -1, 1, 3};
    std::vector<V3> wings;
    for (int x : CO)
      for (int y : CO)
        for (int z : CO) {
          V3 p{x, y, z};
          int n = nThree(p);
          if (n == 3) {
            int k = iCorner.size();
            iCorner[p] = k;
          }
          if (n == 2) wings.push_back(p);
          if (n == 1) {
            int a = abs(y) == 3 ? 0 : abs(x) == 3 ? 1 : 2;
            iC[a][p] = spots[a].size();
            spots[a].push_back(p);
          }
        }
    std::vector<Block> h2;
    static const int BL[7][2] = {{0, 0}, {0, 1}, {1, 1}, {1, 2}, {2, 2}, {2, 3}, {3, 3}};
    for (int ax = 0; ax < 3; ax++)
      for (auto& b : BL)
        for (int t = 1; t <= 3; t++) {
          Block m{ax, b[0], b[1], t};
          if (isH2(m)) h2.push_back(m);
        }
    CHECK(h2.size() == 29, "H2 has %zu moves", h2.size());
    // the two orbits of H2 on the wing positions; "low" is the one that contains the F-L wing with y = -1
    std::set<V3> orb{V3{-3, -1, 3}};
    std::vector<V3> q(orb.begin(), orb.end());
    for (size_t i = 0; i < q.size(); i++)
      for (auto& m : h2) {
        V3 r = m(q[i]);
        if (orb.insert(r).second) q.push_back(r);
      }
    CHECK(orb.size() == 12 && wings.size() == 24, "wing orbit of size %zu", orb.size());
    static const int ED[12][3] = {{-3, 0, 3}, {3, 0, 3}, {-3, 0, -3}, {3, 0, -3}, {0, 3, 3}, {-3, 3, 0}, {0, 3, -3}, {3, 3, 0}, {0, -3, 3}, {-3, -3, 0}, {0, -3, -3}, {3, -3, 0}};
    for (int k = 0; k < 12; k++)
      for (int s = -1; s <= 1; s += 2) {
        V3 p{ED[k][0], ED[k][1], ED[k][2]};
        for (int i = 0; i < 3; i++)
          if (!p[i]) p[i] = s;
        if (orb.count(p)) {
          lowPos[k] = p;
          iLow[p] = k;
        } else {
          highPos[k] = p;
          iHigh[p] = k;
        }
      }
    CHECK(iLow.size() == 12 && iHigh.size() == 12, "every edge has one low and one high wing");
    idx70.assign(256, -1);
    idxF.assign(256, -1);
    for (int m = 0; m < 256; m++)
      if (__builtin_popcount(m) == 4) {
        idx70[m] = pat70.size();
        pat70.push_back(m);
      }
    for (int a = 0; a < 3; a++) {  // colour of the negative side: D, L, B
      solvedMask[a] = 0;
      int co = a == 0 ? 1 : a == 1 ? 0 : 2;
      for (int i = 0; i < 8; i++)
        if (spots[a][i][co] == -3) solvedMask[a] |= 1 << i;
    }
    {
      std::vector<int> v{solvedMask[2]};
      std::set<int> D{solvedMask[2]};
      for (size_t i = 0; i < v.size(); i++)
        for (auto& m : h2) {
          std::vector<int> sp(8);
          for (int k = 0; k < 8; k++) sp[k] = iC[2].at(m(spots[2][k]));
          int t = mapMask(sp, v[i]);
          if (D.insert(t).second) v.push_back(t);
        }
      CHECK(D.size() == 12, "F/B orbit has %zu patterns", D.size());
      for (int t : D) {
        idxF[t] = patF.size();
        patF.push_back(t);
      }
    }
    for (auto& m : h2) {
      char nm[32];
      snprintf(nm, sizeof nm, "%c%d%d.%d", "xyz"[m.ax], m.i, m.j, m.t);
      Move o = mk(nm, m.ax, costOf(m, met), m);
      (o.cost == 1 ? moves : heavy).push_back(o);
    }
    if (compounds)
      for (int ax = 0; ax < 2; ax++)
        for (int t = 1; t <= 3; t += 2) {
          Block a{ax, 3, 3, t}, b{ax, 0, 0, t};  // outer layers turned the same way in space: R L', L R', U D', U' D
          moves.push_back(mk(ax ? (t == 1 ? "UD'" : "U'D") : (t == 1 ? "RL'" : "R'L"), ax, 1, [&](const V3& p) { return a(b(p)); }));
        }
    int S[3] = {idx70[solvedMask[0]], idx70[solvedMask[1]], idxF[solvedMask[2]]}, N[3] = {idx70[255 ^ solvedMask[0]], idx70[255 ^ solvedMask[1]], idxF[255 ^ solvedMask[2]]};
    // the solved cube and its half turns about x (swaps U/D, F/B), y (R/L, F/B), z (U/D, R/L); half turns are even on corners and on low wings
    goals = {cid(S[0], S[1], S[2], 0), cid(N[0], S[1], N[2], 0), cid(S[0], N[1], N[2], 0), cid(N[0], N[1], S[2], 0)};
    // symmetries: signed permutation matrices that keep the z axis, times colour exchanges that keep the goal set
    std::set<u32> gs(goals.begin(), goals.end());
    for (int sw = 0; sw < 2; sw++)
      for (int sg = 0; sg < 8; sg++) {
        int M[3][3] = {{0}};
        int s0 = sg & 1 ? -1 : 1, s1 = sg & 2 ? -1 : 1, s2 = sg & 4 ? -1 : 1;
        if (sw) M[0][1] = s0, M[1][0] = s1;
        else M[0][0] = s0, M[1][1] = s1;
        M[2][2] = s2;
        auto f = [&](const V3& p) {
          V3 r;
          for (int i = 0; i < 3; i++) r[i] = M[i][0] * p[0] + M[i][1] * p[1] + M[i][2] * p[2];
          return r;
        };
        bool keep = iLow.count(f(lowPos[0]));
        Tr t;
        P12 lo2, hi2;  // images of the low and of the high slots
        for (int k = 0; k < 12; k++) {
          lo2[k] = keep ? iLow.at(f(lowPos[k])) : iHigh.at(f(lowPos[k]));
          hi2[k] = keep ? iHigh.at(f(highPos[k])) : iLow.at(f(highPos[k]));
        }
        // pairs (low k, high pi k) are mapped to pairs
        t = keep ? Tr{hi2, invP(lo2), 0} : Tr{lo2, invP(hi2), 1};
        std::vector<int> sp[3];
        int to[3];
        for (int a = 0; a < 3; a++) {
          to[a] = a == 2 ? 2 : a ^ sw;
          sp[a].resize(8);
          for (int i = 0; i < 8; i++) sp[a][i] = iC[to[a]].at(f(spots[a][i]));
        }
        for (int fl = 0; fl < 8; fl++) {
          Sym y;
          y.t = t;
          y.swapAxes = sw;
          memcpy(y.M, M, sizeof M);
          for (int a = 0; a < 3; a++)
            for (int i = 0; i < 8; i++) y.sp[a * 8 + i] = to[a] * 8 + sp[a][i];
          y.c.resize(NC);
          for (int a = 0; a < 3; a++) y.flip[a] = fl >> a & 1;
          for (int u = 0; u < 70; u++)
            for (int r = 0; r < 70; r++)
              for (int q2 = 0; q2 < 12; q2++) {
                int m[3];
                m[to[0]] = mapMask(sp[0], pat70[u]);
                m[to[1]] = mapMask(sp[1], pat70[r]);
                m[2] = mapMask(sp[2], patF[q2]);
                for (int a = 0; a < 3; a++)
                  if (y.flip[a]) m[a] ^= 255;
                CHECK(idxF[m[2]] >= 0, "a symmetry leaves the F/B orbit");
                for (int b = 0; b < 2; b++) y.c[cid(u, r, q2, b)] = cid(idx70[m[0]], idx70[m[1]], idxF[m[2]], b);
              }
          std::set<u32> im;
          for (u32 g : goals) im.insert(y.c[g]);
          if (im == gs) sym.push_back(y);
        }
      }
    CHECK(sym.size() == 64, "%zu symmetries", sym.size());
    // every symmetry must map every move to a move (same cost)
    for (auto& y : sym)
      for (auto* set : {&moves, &heavy})
        for (auto& m : *set) {
          Tr w = composeT(composeT(y.t, m.t), invertT(y.t));
          bool ok = false;
          for (auto& n : *set)
            if (n.t == w) {
              bool same = true;
              for (int c = 0; c < NC && same; c++) same = y.c[m.c[c]] == n.c[y.c[c]];
              ok |= same;
            }
          CHECK(ok, "symmetry does not map move %s to a move", m.name.c_str());
        }
  }
};
