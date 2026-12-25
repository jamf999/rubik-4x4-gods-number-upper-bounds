// rescue.cpp -- the positions of bad12.cpp: one move before the end of a 7-move stage 1, and no ending puts stage 2 within 8 moves.  Do 9 moves of
// stage 2 lead to a stage 3 start within 13 moves, for some ending, some legal labelling and some solution?  Then stages 1 + 2 + 3 take at most
// 7 + 9 + 13 = 29 moves there too.
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/rescue" rescue.cpp
//   MS3_DIR=<folder of res13.*> S2_DIR=<folder of R_BTM_ext47_*.bin> nice -n 10 "$TMPDIR/rescue" BAD OUT [K N]
//     BAD = output of bad12, OUT = the solutions found; K N: only the lines i (from 0) with i % N == K.  The shards res13.* come from
//     MS3_KEEP=1 merged_stage3_btmc  and hold exactly the states of merged stage 3 that need more than 13 moves with the 33 moves.
//     RESCUE_SEED=s: other random choices.
//
// POSITIONS.  A line "n  C B Q p  pairing" of BAD is a position P, one move before the end of stage 1, as far as stage 2 can see it.
//   Stage 3 also sees
//     which 4 of the 8 spots in C have colour D and which 4 of the other 8 colour L     70 x 70
//     parity of (dedge permutation) xor (corner permutation)                             2
// and a line stands for C and its complement, B and its complement: 4 x 9,800 = 39,200 variants.  Every variant needs a solution.
// SEARCH.  Take a random ending of stage 1 and a random legal labelling, and look up in the table R_BTM_ext47_9 whether 9 moves of stage 2 can do.
//   If so, find a random solution of at most 9 moves (at most 3 moves into the ball of radius 6 around the goals, then downhill).  The solution, as
//   a permutation of the pieces, takes each variant to a stage 3 start.  The variants whose start is in res13 are the ones it does not settle; go
//   on until every variant is settled by one of the solutions found.
//   Stage 3 wants the U/D colours on U/D: if they end on R/L, the cube is turned by a quarter about the F/B axis first, which is free.
// OUT: the line of BAD, then for each solution "| m r W  D L B b : w1 w2 ..": make the block turn m (row of BMV in up4.h), which ends stage 1, and
//   turn the cube by the rotation r (row of SYM); the wings that P has on the places of W are the low ones; then make the moves w1 w2 .. (rows of
//   BMV; 63..66 are R' L, R L', U' D, U D').  D L B b is an example of a variant that this solution settles and the ones before it do not: spots of
//   the three colours, and the parity of (edge on which pair i of the line belongs) xor (corner permutation).
// CHECKS.  Layer sizes of the ball = log of stage2z; on random states "solved within 8 / 9" = the tables R_BTM_ext47_8 / _9; every end state is even.
//   "verify33 .. cert" checks every line for all variants; check_rescue.py replays a sample on stickers, down to the solved 4x4x4 with paired edges.
#pragma clang diagnostic ignored "-Wreturn-type"
#include <functional>
#define main ms3_main
#include "../merged_stage3_btmc.cpp"
#undef main
#undef CHECK
namespace s2 {
#define main s12x_main
#include "../merge12/s12x.cpp"
#undef main
}  // namespace s2
#undef CHECK
#define CHECK(x, ...)                                                                                                                                \
  do {                                                                                                                                               \
    if (!(x)) ::die(__VA_ARGS__);                                                                                                                    \
  } while (0)
namespace alt = s2::alt;
using s2::Model;

struct S2 {  // stage 2 state: low wing set, class of the U/D spots, class of the F/B pattern, wing parity
  u32 S;
  int c, f, p;
};
struct Ball {  // all stage 2 states within 6 moves of the goals, one per class of the 32 symmetries (all images if the wing set has symmetries)
  static const int R = 6, LG = 24;
  const Model& M;
  vector<u64> h;  // (key + 1) | depth << 40
  u64 slot(u64 k) const { return k * 0x9E3779B97F4A7C15ull >> (64 - LG); }
  static u64 key(u32 row, int c, int f, int p) { return row | (u64)c << 17 | (u64)f << 30 | (u64)p << 36; }
  int find(u64 k) const {
    for (u64 s = slot(k);; s = (s + 1) & ((1 << LG) - 1)) {
      if (!h[s]) return 99;
      if ((h[s] & 0xFFFFFFFFFFull) == k + 1) return h[s] >> 40;
    }
  }
  int depth(const S2& x) const {
    const u32 cl = M.cls[M.rank(x.S)], a = cl & 31;
    return find(key(cl >> 5, M.cA[a][x.c], M.fA[a][x.f], x.p));
  }
  Ball(const Model& M_) : M(M_), h(1 << LG, 0) {
    CHECK(M.NR < 1 << 17, "rows");
    static const u64 LOG[R + 1] = {48, 288, 5904, 121216, 2451128, 53997944, 1181105664};
    vector<u64> cur, nx;
    u64 states = 0, stored = 0;
    auto insert = [&](const S2& x, int d) {  // all images whose wing set is the representative
      const u32 row = M.cls[M.rank(x.S)] >> 5;
      bool first = true;
      for (int a = 0; a < 32; a++) {
        if (M.actS(a, x.S) != M.rep[row]) continue;
        const u64 k = key(row, M.cA[a][x.c], M.fA[a][x.f], x.p);
        u64 s = slot(k);
        while (h[s] && (h[s] & 0xFFFFFFFFFFull) != k + 1) s = (s + 1) & ((1 << LG) - 1);
        if (h[s]) continue;
        h[s] = (k + 1) | (u64)d << 40;
        states += 4 * M.orb[row];
        stored++;
        if (first) nx.push_back(k);
        first = false;
      }
    };
    for (auto& g : M.goals())
      for (int f : M.f12) insert({g.S, M.cidx(g.C), f, 0}, 0);
    for (int d = 0;; d++) {
      CHECK(states == LOG[d], "stage 2 layer %d has %llu states, not %llu", d, states, LOG[d]);
      if (d == R) break;
      cur.swap(nx);
      nx.clear();
      states = 0;
      for (u64 k : cur) {
        const S2 x{M.rep[k & 0x1FFFF], (int)(k >> 17 & 8191), (int)(k >> 30 & 63), (int)(k >> 36 & 1)};
        for (size_t m = 0; m < M.mv.size(); m++) {
          const S2 y = step(M, x, m);
          if (depth(y) == 99) insert(y, d + 1);
        }
      }
    }
    printf("stage 2 ball of radius %d: layers as in the log of stage2z, %llu entries  [%.0fs, %.2f GB]\n", R, stored, el(), footprint() / 1e9);
  }
  static vector<s2::MT> mw;  // the kept moves on wing sets
  static S2 step(const Model& M, const S2& x, int m) { return {mw[m](x.S), M.cM[m][x.c], M.fM[m][x.f], x.p ^ M.mv[m].pf}; }
};
vector<s2::MT> Ball::mw;

struct Solver {
  const Model& M;
  const Ball& B;
  mt19937_64 rng;
  vector<int> ord[3], word;  // word = indices into M.mv
  Solver(const Model& m, const Ball& b, u64 seed) : M(m), B(b), rng(seed) {
    for (auto& o : ord)
      for (size_t i = 0; i < M.mv.size(); i++) o.push_back(i);
  }
  bool dfs(const S2& x, int left, int budget) {  // exactly `left` moves, then downhill
    if (!left) {
      int d = B.depth(x);
      if (d > budget) return false;
      S2 y = x;
      while (d) {
        const int s = rng() % M.mv.size();
        bool ok = false;
        for (size_t i = 0; i < M.mv.size() && !ok; i++) {
          const int m = (s + i) % M.mv.size();
          const S2 z = Ball::step(M, y, m);
          if (B.depth(z) == d - 1) {
            y = z;
            word.push_back(m);
            ok = true;
          }
        }
        CHECK(ok, "no way down from depth %d", d);
        d--;
      }
      return true;
    }
    for (int m : ord[left - 1]) {
      word.push_back(m);
      if (dfs(Ball::step(M, x, m), left - 1, budget - 1)) return true;
      word.pop_back();
    }
    return false;
  }
  bool solve(const S2& x, int len) {  // a random solution of at most len <= 9 moves
    for (auto& o : ord) shuffle(o.begin(), o.end(), rng);
    word.clear();
    for (int n = 0; n <= 3 && n <= len; n++)
      if (dfs(x, n, min<int>(Ball::R, len - n) + n)) return true;
    return false;
  }
};

typedef array<u64, 154> Bits;  // variants (D choice * 70 + L choice) * 2 + parity
struct Deep {                  // the states of merged stage 3 beyond 13 moves
  vector<const u8*> rec;
  u64 states = 0;
  Deep() : rec(NROWS, nullptr) {
    u64 rows = 0;
    for (int i = 0; i < NR2; i++) {
      size_t n;
      const u8* p = loadShard(i, n);
      for (size_t a = 0; a < n; a += recSize(p + a)) {
        const u32 id = recId(p + a);
        CHECK(id < NROWS && !rec[id], "row twice");
        rec[id] = p + a;
        rows++;
        states += (u64)(64 / stabN[id]) * recCount(p + a);
      }
    }
    CHECK(rows == NROWS, "rows");
  }
};
static int cubieParity(const u8* c) {
  int q[8];
  for (int i = 0; i < 24; i++) q[CCUB[i]] = CCUB[c[i]];
  return alt::odd(q, 8);
}
struct Pos {             // what stage 2 sees of a position
  u8 mate[24], num[24];  // the partner of the wing on a place, and the number of its pair
  u32 C, B, Q;           // spots of the U/D colours (or of R/L), of colour B (or F), of both F/B colours
};
struct Judge {
  const Deep& D;
  alt::Perm turn;           // a quarter turn of the cube about the F/B axis
  int sub4[256], set4[70];  // the 70 choices of 4 out of 8 spots
  Judge(const Deep& d) : D(d) {
    int n = 0;
    for (int i = 0; i < 256; i++) {
      sub4[i] = __builtin_popcount(i) == 4 ? n : -1;
      if (sub4[i] >= 0) set4[n++] = i;
    }
    CHECK(n == 70, "subsets");
    bool found = false;
    for (int s = 0; s < 48 && !found; s++)
      if (SYM[s].det == 1 && mp(SYM[s].x, UDs) == ::RLs && mp(SYM[s].x, ::FBs) == ::FBs) {
        turn = alt::ofSym(s);
        found = true;
      }
    CHECK(found, "quarter turn");
  }
  // out[q] = variants that G takes to depth 14; q & 1: the U/D colours are on the complement of C, q & 2: colour B is on Q without B
  void deep(const Pos& e, const alt::Perm& G0, Bits* out) const {
    for (int q = 0; q < 4; q++) out[q].fill(0);
    for (int cc = 0; cc < 2; cc++) {
      const u32 rest = s2::ALL ^ e.Q, Cs = cc ? rest ^ e.C : e.C, Os = rest ^ Cs;
      alt::Perm G = G0;
      if (mp(G.x, Cs) != UDs) G = alt::after(turn, G0);
      CHECK(mp(G.x, Cs) == UDs && mp(G.x, Os) == ::RLs, "stage 2 is not finished: centres");
      const alt::Perm I = alt::inverse(G);
      u8 pi[12];
      int num[12], pc[12];
      for (int j = 0; j < 12; j++) {
        const int x = I.w[lo[j]], h = inH[G.w[e.mate[x]]];
        CHECK(h >= 0, "stage 2 is not finished: wings");
        pi[j] = pc[j] = h;
        num[j] = e.num[x];
      }
      CHECK(!alt::odd(pc, 12), "odd matching");
      const int par = alt::odd(num, 12) ^ cubieParity(G.c);
      const u64 k = canonRow(rowOfPerm(pi));
      const u8* r = D.rec[rowId(k >> 16)];
      if (!recCount(r)) continue;
      const u16* back = si[k & 15].data();
      unpackRow(r, [&](u32 x) {
        const int c0 = repc[back[x]];
        for (int z = 0; z < 4; z++) {
          const int c = sy[idSym].c[z][c0];
          const u32 fb = mp(I.x, pF[c / 2 % 12]);
          const int pp = fb == e.B ? 0 : fb == (e.Q ^ e.B) ? 1 : -1;
          if (pp < 0) continue;
          const int d = sub4[s2::pextS(mp(I.x, pU[c / 1680]), Cs)], l = sub4[s2::pextS(mp(I.x, pR[c / 24 % 70]), Os)];
          CHECK(d >= 0 && l >= 0, "centre patterns");
          const int v = (d * 70 + l) * 2 + ((c & 1) ^ par);
          out[cc + 2 * pp][v >> 6] |= 1ull << (v & 63);
        }
      });
    }
  }
};

struct Bad {
  int n, p;
  u32 C, B, Q;
  array<u8, 24> r;
};
struct End {  // block turn m, then turn r of the whole cube
  int m, r;
  alt::Perm h;
};
// all endings of stage 1 in one move, up to the 8 turns of the cube that keep the F/B axis
static vector<End> endings(const Model& M, u32 B, u32 Q) {
  vector<alt::Perm> frame;
  for (int s = 0; s < 48; s++)
    if (SYM[s].det == 1 && mp(SYM[s].x, ::FBs) == ::FBs) frame.push_back(alt::ofSym(s));
  map<alt::Perm, End> e;
  for (int m = 0; m < NBM; m++)
    for (int r = 0; r < 48; r++) {
      if (SYM[r].det != 1) continue;
      const alt::Perm h = alt::after(alt::ofSym(r), alt::ofMove(m));
      if (mp(h.x, Q) == ::FBs && count(M.pat12.begin(), M.pat12.end(), mp(h.x, B))) e.emplace(alt::canonical(frame, h), End{m, r, h});
    }
  vector<End> v;
  for (auto& x : e) v.push_back(x.second);
  CHECK(v.size() == 6, "%zu endings", v.size());
  return v;
}
struct Cand {
  int m, r;  // the ending
  u32 W;
  vector<int> word;
  u32 D, L, B;  // example of a variant
  int b;
};

int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  CHECK((ac == 3 || ac == 5) && getenv("MS3_DIR") && getenv("S2_DIR"), "usage: MS3_DIR=.. S2_DIR=.. rescue BAD OUT [K N]");
  const u64 K = ac == 5 ? atoi(av[3]) : 0, N = ac == 5 ? atoi(av[4]) : 1;
  startWatchdog();
  const u64 seed = getenv("RESCUE_SEED") ? atoll(getenv("RESCUE_SEED")) : 1;
  // stage 3
  workDir = getenv("MS3_DIR");
  LAST = BALL + HOPS;
  setupGeometry();
  setupColumns();
  setupSymV();
  enumerateRows();
  const Deep deep;
  const Judge J(deep);
  printf("merged stage 3: %llu states are farther than %d moves  [%.0fs, %.2f GB]\n", deep.states, LAST, el(), footprint() / 1e9);
  // stage 2
  Model M(2, s2::EXT47);
  s2::Cols C(M);
  for (auto& m : M.mv) Ball::mw.push_back(s2::mk(s2::MOVES[m.id].w));
  const Ball ball(M);
  vector<alt::Perm> mperm;
  for (auto& m : M.mv) mperm.push_back(s2::permOfBM(s2::MOVES[m.id]));
  int fd[2];
  for (int i = 0; i < 2; i++)
    CHECK((fd[i] = open((string(getenv("S2_DIR")) + "/R_BTM_ext47_" + to_string(8 + i) + ".bin").c_str(), O_RDONLY)) >= 0, "tables");
  auto within = [&](int t, u32 W, u32 q, int p) {  // is the start state in the table of depth 8 + t?
    const size_t B = ((size_t)M.NC * 12 + 7) / 8;
    const u32 cl = M.cls[M.rank(W)];
    const size_t col = (size_t)C.act[cl & 31][q] * 2 + p;
    u8 x;
    CHECK(pread(fd[t], &x, 1, (cl >> 5) * B + (col >> 3)) == 1, "read");
    return x >> (col & 7) & 1;
  };
  {  // random start states against the tables
    atomic<int> n8(0), n9(0);
    const int NT = 6000;
    par(NT, 20, [&](size_t a, size_t b, int) {
      Solver S(M, ball, a + 77);
      for (size_t i = a; i < b; i++) {
        const u32 q = S.rng() % (M.NC * C.nf), W = M.sets[S.rng() % M.sets.size()];
        const int p = S.rng() & 1;
        for (int t = 0; t < 2; t++) {
          const bool in = within(t, W, q, p);
          CHECK(S.solve({W, (int)(q / C.nf), C.fl[q % C.nf], p}, 8 + t) == in, "solver and table %d disagree", 8 + t);
          CHECK(!in || (int)S.word.size() <= 8 + t, "long solution");
          (t ? n9 : n8) += in;
        }
      }
    });
    printf("%d random start states: %d solved within 8 and %d within 9, exactly those of the tables  [%.0fs]\n", NT, (int)n8, (int)n9, el());
  }
  // the list
  vector<Bad> bad;
  {
    FILE* f = fopen(av[1], "r");
    CHECK(f, "cannot open %s", av[1]);
    Bad b;
    for (u64 line = 0; fscanf(f, "%d %u %u %u %d", &b.n, &b.C, &b.B, &b.Q, &b.p) == 5; line++) {
      u32 all = 0;
      for (auto& x : b.r) {
        int v;
        CHECK(fscanf(f, "%d", &v) == 1 && v >= 0 && v < 24, "list");
        x = v;
        all |= 1u << v;
      }
      CHECK(all == s2::ALL && !(b.B & ~b.Q) && !(b.C & b.Q) && __builtin_popcount(b.Q) == 8 && __builtin_popcount(b.B) == 4 &&
                __builtin_popcount(b.C) == 8 && (b.p | 1) == 1,
            "list");
      if (line % N == K) bad.push_back(b);
    }
    CHECK(feof(f), "list");
    fclose(f);
  }
  printf("%zu bad positions, %zu variants\n", bad.size(), bad.size() * 39200);
  vector<vector<Cand>> sol(bad.size());
  vector<u32> left(bad.size(), 0), tried(bad.size(), 0), unsolved(bad.size(), 0);
  atomic<size_t> done(0);
  atomic<u64> firstDeep(0);
  par(bad.size(), 1, [&](size_t a, size_t b, int) {
    for (size_t i = a; i < b; i++) {
      Solver S(M, ball, seed * 1000003 + i);
      Pos e;
      e.C = bad[i].C;
      e.B = bad[i].B;
      e.Q = bad[i].Q;
      const vector<End> G6 = endings(M, e.B, e.Q);
      u8 s[12], t[12];
      for (int j = 0; j < 12; j++) {
        s[j] = bad[i].r[2 * j];
        t[j] = bad[i].r[2 * j + 1];
        e.mate[s[j]] = t[j];
        e.mate[t[j]] = s[j];
        e.num[s[j]] = e.num[t[j]] = j;
      }
      const int flip = s2::signMS(s, t) ^ bad[i].p;  // parity of the number of exchanged pairs of a legal labelling
      Bits open[4], now[4];
      for (auto& o : open) {
        o.fill(~0ull);
        o[153] = (1ull << (9800 - 153 * 64)) - 1;
      }
      auto count = [&] {
        u32 n = 0;
        for (auto& o : open)
          for (u64 x : o) n += __builtin_popcountll(x);
        return n;
      };
      u32 n = count();
      CHECK(n == 39200, "variants");
      while (n && tried[i] < 200000) {
        Cand c;
        const End& en = G6[S.rng() % 6];
        const alt::Perm& g = en.h;
        c.m = en.m;
        c.r = en.r;
        u32 v = S.rng() & 4095;
        if ((__builtin_popcount(v) & 1) != flip) v ^= 1;
        c.W = 0;
        for (int j = 0; j < 12; j++) c.W |= 1u << (v >> j & 1 ? t[j] : s[j]);
        const S2 x{mp(g.w, c.W), M.cidx(mp(g.x, e.C)), M.fidx(mp(g.x, e.B)), bad[i].p ^ alt::odd(g.w, 24)};
        tried[i]++;
        if (!within(1, x.S, x.c * C.nf + C.pos[x.f], x.p)) {
          unsolved[i]++;
          continue;
        }
        CHECK(S.solve(x, 9), "no solution of 9 moves, but the table says that there is one");
        CHECK(S.word.size() == 9, "a solution of %zu moves: the position is not bad", S.word.size());
        c.word = S.word;
        alt::Perm G = g;
        for (int m : c.word) G = alt::after(mperm[m], G);
        J.deep(e, G, now);
        if (sol[i].empty())
          for (auto& o : now)
            for (u64 y : o) firstDeep += __builtin_popcountll(y);
        u32 gain = 0;
        for (int q = 0; q < 4; q++)
          for (int w = 0; w < 154; w++) gain += __builtin_popcountll(open[q][w] & ~now[q][w]);
        if (!gain) continue;
        u32 pick = S.rng() % gain;
        for (int q = 0; q < 4; q++)
          for (int w = 0; w < 154; w++) {
            u64 y = open[q][w] & ~now[q][w];
            const u32 m = __builtin_popcountll(y);
            if (pick < m) {
              while (pick--) y &= y - 1;
              const int z = w * 64 + __builtin_ctzll(y);
              const u32 rest = s2::ALL ^ e.Q, Cs = q & 1 ? rest ^ e.C : e.C;
              c.D = s2::pdepS(J.set4[z / 140], Cs);
              c.L = s2::pdepS(J.set4[z / 2 % 70], rest ^ Cs);
              c.B = q & 2 ? e.Q ^ e.B : e.B;
              c.b = z & 1;
              pick = ~0u;
            } else if (pick != ~0u) pick -= m;
            open[q][w] &= now[q][w];
          }
        sol[i].push_back(c);
        n -= gain;
        CHECK(n == count(), "counting");
      }
      left[i] = n;
      done++;
    }
  });
  // report and certificate
  u64 stuck = 0, sols = 0, tr = 0, un = 0;
  size_t most = 0;
  map<size_t, u64> hist;
  FILE* f = fopen(av[2], "w");
  CHECK(f, "cannot write %s", av[2]);
  for (size_t i = 0; i < bad.size(); i++) {
    if (left[i]) {
      if (stuck++ < 10)
        printf("  NOT SETTLED: line %llu (case %d): %u variants left after %u attempts\n", i * N + K + 1, bad[i].n, left[i], tried[i]);
    }
    hist[sol[i].size()]++;
    most = max(most, sol[i].size());
    sols += sol[i].size();
    tr += tried[i];
    un += unsolved[i];
    fprintf(f, "%d  %u %u %u %d ", bad[i].n, bad[i].C, bad[i].B, bad[i].Q, bad[i].p);
    for (u8 x : bad[i].r) fprintf(f, " %d", x);
    for (auto& c : sol[i]) {
      fprintf(f, " | %d %d %u  %u %u %u %d :", c.m, c.r, c.W, c.D, c.L, c.B, c.b);
      for (int m : c.word) fprintf(f, " %d", M.mv[m].id);
    }
    fprintf(f, "\n");
  }
  CHECK(!fclose(f), "write");
  printf("%zu positions: %llu attempts, %llu of them without a solution of 9 moves; %.2f variants of 39,200 are at depth 14 after the first solution "
         "on average\n",
         bad.size(), tr, un, (double)firstDeep / max<size_t>(1, bad.size()));
  printf("solutions needed:");
  for (auto& x : hist) printf("  %zu: %llu", x.first, x.second);
  printf("\n");
  if (stuck) printf("FAILED: %llu of %zu positions have variants that were not settled", stuck, bad.size());
  else printf("RESULT: every variant of all %zu positions has 9 moves of stage 2 that lead to a stage 3 start within %d moves", bad.size(), LAST);
  printf("  [%.0fs, peak %.2f GB]\n", el(), peakMem / 1e9);
  return stuck != 0;
}
