// cert.cpp -- point 4: every solution of 1 + 9 moves is replayed, and the stage 3 starts it leads to are looked up in my own depth data.
//   cert prep CERT GROUPS BAD...       checks every solution move by move; writes the (row, group)s it needs, each once
//   cert union CERT GROUPS BITS        with the answer of "s3 groups": is every variant of every position settled?
//   cert pick CERT N SEED OUT          N random cubes at bad positions, with the ways to stage 3: see replay.py
// A line of CERT:  case  C B Q p  s0 t0 .. s11 t11 | m r W  (four numbers of the author, not used) : w1 .. w9 | m r W ..
//   m = last block turn of stage 1, r = turn of the whole cube after it, W = the places (before m) of the wings that are called low,
//   w = the 9 moves of stage 2: rows of the 63 block turns, 63..66 = compounds.
//
// VARIANTS of a position.  U/D colours on the spots C and R/L colours on the other 8 (e = 0), or the other way round (e = 1); which 4 of them have
//   colour D (70); which 4 of the others have colour L (70); B on the spots B, or on Q - B (2); beta (2).  78,400 / 2 = 39,200 with e = 0, 1:
//   exchanging the names of two pairs of opposite colours (B-F and D-U, ..) is a turn of the cube, so B is kept and D may be taken with the first spot:
//   2 x 35 x 70 x 2 = 2 x 4,900 different ones.
//   beta = parity of the corners + parity of (pair i of the line -> number of the edge it is), a property of the real cube.
// THE STAGE 3 START.  X = m, r, w1 .. w9 and, if the U/D colours end on R/L, a quarter turn of the cube about the F/B axis.  If the low wings end on
//   HIGH the names low/high are exchanged.  b = beta + parity of X on the corners + parity of (pair i -> number of the LOW place of its low wing).
#include <atomic>
#include <memory>
#include "checker.h"

int main(int ac, char** av) {
  guard(3.0, 8);
  NEED(ac >= 4, "usage: see the head of the file");
  const std::string mode = av[1];
  const Geo G;
  const S3Model M(G, 33);
  const Checker K(G, M);
  const std::vector<Pos> all = readAll(av[2]);
  size_t nsol = 0;
  std::map<int, size_t> many;
  for (auto& o : all) nsol += o.sol.size(), many[o.sol.size()]++;
  printf("%zu positions with %zu solutions (", all.size(), nsol);
  for (auto& x : many) printf(" %zu with %d;", x.second, x.first);
  printf(" )  [%.0f s]\n", now());

  if (mode == "prep") {
    // the positions are exactly those of my list
    typedef std::array<u32, 16> Name;
    auto name = [](u32 C, u32 B, u32 Q, int p, const u8* s, const u8* t) {
      Name a{C, B, Q, (u32)p};
      for (int i = 0; i < 12; i++) a[4 + i] = std::min(s[i], t[i]) * 24 + std::max(s[i], t[i]);
      std::sort(a.begin() + 4, a.end());
      return a;
    };
    std::vector<Name> mine, theirs;
    for (int k = 4; k < ac; k++) {
      FILE* f = fopen(av[k], "r");
      NEED(f, "cannot read %s", av[k]);
      int v[29];
      for (;;) {
        int i = 0;
        while (i < 29 && fscanf(f, "%d", &v[i]) == 1) i++;
        if (i < 29) {
          NEED(!i, "a broken line");
          break;
        }
        u8 s[12], t[12];
        for (int j = 0; j < 12; j++) s[j] = v[5 + 2 * j], t[j] = v[6 + 2 * j];
        mine.push_back(name(v[1], v[2], v[3], v[4], s, t));
      }
      fclose(f);
    }
    for (auto& o : all) theirs.push_back(name(o.C, o.B, o.Q, o.p, o.s, o.t));
    std::sort(mine.begin(), mine.end()), std::sort(theirs.begin(), theirs.end());
    NEED(std::adjacent_find(mine.begin(), mine.end()) == mine.end(), "my list has a position twice");
    NEED(mine == theirs, "the positions with solutions are not those of my list (%zu)", mine.size());
    printf("they are exactly the %zu positions of my own list  [%.0f s]\n", mine.size(), now());
    std::vector<std::vector<u64>> keys(NT);
    std::atomic<u64> cubes{0}, compound{0};
    par(all.size(), 256, [&](size_t a, size_t b, int th) {
      std::mt19937_64 g(a * 1000003 + 17);
      for (size_t i = a; i < b; i++) {
        const Pos& o = all[i];
        for (auto& z : o.sol) {
          K.rules(o, z);
          for (int e = 0; e < 2; e++) {
            const Checker::Way y = K.way(o, z, e);
            keys[th].push_back(y.key);
            // one real cube of a random variant of this kind, turned move by move
            const u32 E = 0xFFFFFF ^ o.Q ^ o.C, ud = e ? E : o.C, rl = e ? o.C : E;
            auto half = [&](u32 s) {
              while (__builtin_popcount(s) > 4) s &= ~(1u << (g() % 24));
              return s;
            };
            const u32 D = half(ud), L = half(rl);
            const bool bIsB = g() & 1;
            Checker::Cube c;
            const int beta = K.build(o, e, D, L, bIsB, g, c);
            K.turn(c, K.move[z.m]);
            K.turn(c, G.sym[z.r]);
            u32 bs = 0;
            for (int j = 0; j < 24; j++) {
              const int k = c.col[G.stkI.at(G.cen[j])];
              NEED((k >= 4) == (G.face[j] >= 4), "stage 1 does not end on the stickers");
              if (k == 4) bs |= 1u << j;
            }
            NEED(G.isP12(bs), "pattern after stage 1");
            for (int w : z.w) {
              if (w >= 63) {  // the block turn and the turn of the whole cube one after the other
                static const std::vector<Compound> cc = compounds(G);
                static const std::vector<Perm> grip = [&] {
                  std::vector<Perm> v;
                  for (auto& q : cc) v.push_back(G.perm([&](const Sticker& s) { return Sticker(mul(q.regrip, s.first), mul(q.regrip, s.second)); }));
                  return v;
                }();
                K.turn(c, G.mp[cc[w - 63].inner]);
                K.turn(c, grip[w - 63]);
                compound++;
              } else K.turn(c, G.mp[w]);
            }
            if (c.col[G.stkI.at(G.cen[8])] / 2 != 1) K.turn(c, K.quarter);
            const State real = K.state(c);
            State s = y.s;
            s.u = Geo::img(y.X.x, D) >> 8, s.r = Geo::img(y.X.x, L);
            if (!bIsB) s.f ^= 255;
            s.b ^= beta;
            NEED(s == real, "case %d: the cube is not where the short calculation puts it", o.n);
            cubes++;
          }
        }
      }
    });
    std::vector<u64> u;
    for (auto& k : keys) u.insert(u.end(), k.begin(), k.end());
    std::sort(u.begin(), u.end());
    u.erase(std::unique(u.begin(), u.end()), u.end());
    FILE* f = fopen(av[3], "wb");
    NEED(f && fwrite(u.data(), 8, u.size(), f) == u.size() && !fclose(f), "cannot write %s", av[3]);
    printf("RESULT cert prep: all %zu solutions keep the rules; %llu coloured cubes (%llu compound moves) end where they should; %zu different groups of 4,900 slots  [%.0f s]\n",
           nsol, (u64)cubes, (u64)compound, u.size(), now());
    return 0;
  }
  if (mode == "union") {
    NEED(ac == 5, "usage");
    std::vector<u64> u;
    FILE* f = fopen(av[3], "rb");
    NEED(f, "cannot read %s", av[3]);
    for (u64 x; fread(&x, 8, 1, f) == 1;) u.push_back(x);
    fclose(f);
    std::vector<u64> bits(u.size() * 77);
    f = fopen(av[4], "rb");
    NEED(f && fread(bits.data(), 8, bits.size(), f) == bits.size() && fgetc(f) == EOF, "cannot read %s", av[4]);
    fclose(f);
    printf("%zu groups loaded  [%.0f s, %.2f GB]\n", u.size(), now(), memNow() / 1e9);
    std::atomic<u64> open{0}, openPos{0}, checked{0}, needAll{0};
    std::mutex mu;
    std::map<int, u64> used;
    par(all.size(), 64, [&](size_t a, size_t b, int) {
      std::vector<u16> map(4900);
      for (size_t i = a; i < b; i++) {
        const Pos& o = all[i];
        bool bad = false;
        int need = 0;
        for (int e = 0; e < 2; e++) {
          const u32 E = 0xFFFFFF ^ o.Q ^ o.C, ud = e ? E : o.C, rl = e ? o.C : E;
          int us[8], rs[8], n = 0;
          for (int j = 0; j < 24; j++)
            if (ud >> j & 1) us[n++] = j;
          n = 0;
          for (int j = 0; j < 24; j++)
            if (rl >> j & 1) rs[n++] = j;
          u64 cov[77] = {0};
          for (size_t q = 0; q < o.sol.size(); q++) {
            const Checker::Way y = K.way(o, o.sol[q], e);
            const size_t k = std::lower_bound(u.begin(), u.end(), y.key) - u.begin();
            NEED(k < u.size() && u[k] == y.key, "a group is missing");
            const u64* have = &bits[k * 77];
            // variant (D with the first spot: 35) x (L: 70) x (beta) -> slot
            u64 hit[77] = {0};
            u64 seen[77] = {0};
            State s = y.s;
            const Act& g = M.symAct[y.g];
            u8 du[35], lr[70];
            for (int v = 0; v < 35; v++) {
              u32 x = 0;
              for (int j = 0; j < 8; j++)
                if (M.s35[v] >> j & 1) x |= 1u << y.X.x[us[j]];
              NEED(!(x & ~G.UD), "U/D colours");
              du[v] = x >> 8;
            }
            for (int v = 0; v < 70; v++) {
              u32 x = 0;
              for (int j = 0; j < 8; j++)
                if (M.s70[v] >> j & 1) x |= 1u << y.X.x[rs[j]];
              NEED(!(x & ~G.RL), "R/L colours");
              lr[v] = x;
            }
            // only the sets of spots change from variant to variant, so P is not moved each time
            const u8 f2 = g.f[s.f];
            for (int v = 0; v < 35; v++)
              for (int w = 0; w < 70; w++) {
                State t;
                t.u = g.swapSpot ? g.r[lr[w]] : g.u[du[v]];
                t.r = (g.swapSpot ? g.u[du[v]] : g.r[lr[w]]) ^ (g.fix ? 255 : 0);
                t.f = f2;
                t.b = s.b ^ g.b;
                const int sl = M.slot(t);
                NEED(sl / 4900 == (int)(y.key & 7), "group");
                for (int be = 0; be < 2; be++) {
                  const int x = (sl ^ be) % 4900, var = (v * 70 + w) * 2 + be;
                  seen[x >> 6] |= 1ull << (x & 63);
                  if (have[x >> 6] >> (x & 63) & 1) hit[var >> 6] |= 1ull << (var & 63);
                }
              }
            int c = 0;
            for (int w = 0; w < 77; w++) c += __builtin_popcountll(seen[w]);
            NEED(c == 4900, "two variants with one slot");
            checked += 4900;
            for (int w = 0; w < 77; w++) cov[w] |= hit[w];
            c = 0;
            for (int w = 0; w < 77; w++) c += __builtin_popcountll(cov[w]);
            need = std::max<int>(need, q + 1);
            if (c == 4900) break;
          }
          int c = 0;
          for (int w = 0; w < 77; w++) c += __builtin_popcountll(cov[w]);
          open += 4900 - c;
          if (c < 4900) bad = true;
        }
        openPos += bad;
        needAll += need;
        std::lock_guard<std::mutex> l(mu);
        used[need]++;
      }
    });
    for (auto& x : used) printf("  %llu positions are settled by their first %d solution%s\n", x.second, x.first, x.first > 1 ? "s together" : "");
    printf("RESULT cert union: %zu positions, %llu with a variant that is NOT settled, %llu such variants; %llu look-ups  [%.0f s]\n", all.size(), (u64)openPos, (u64)open,
           (u64)checked, now());
    return openPos != 0;
  }
  if (mode == "pick") {
    // cubes for the replays: 96 colours at P, then m r w1..w9 and the state at the start of stage 3
    NEED(ac == 6, "usage");
    std::mt19937_64 g(atoi(av[4]));
    FILE* f = fopen(av[5], "w");
    NEED(f, "cannot write %s", av[5]);
    for (int i = 0; i < atoi(av[3]); i++) {
      const Pos& o = all[g() % all.size()];
      const int e = g() & 1;
      const u32 E = 0xFFFFFF ^ o.Q ^ o.C, ud = e ? E : o.C, rl = e ? o.C : E;
      auto half = [&](u32 s) {
        while (__builtin_popcount(s) > 4) s &= ~(1u << (g() % 24));
        return s;
      };
      const u32 D = half(ud), L = half(rl);
      const bool bIsB = g() & 1;
      Checker::Cube c;
      const int beta = K.build(o, e, D, L, bIsB, g, c);
      for (auto& z : o.sol) {  // one line per solution of the list; at least one of them has to be good for this cube
        const Checker::Way y = K.way(o, z, e);
        State s = y.s;
        s.u = Geo::img(y.X.x, D) >> 8, s.r = Geo::img(y.X.x, L);
        if (!bIsB) s.f ^= 255;
        s.b ^= beta;
        fprintf(f, "%d %d |", i, o.n);
        for (int j = 0; j < 96; j++) fprintf(f, " %d", c.col[j]);
        fprintf(f, " | %d %d", z.m, z.r);
        for (int w : z.w) fprintf(f, " %d", w);
        fprintf(f, " |");
        for (int j = 0; j < 12; j++) fprintf(f, " %d", s.P[j]);
        fprintf(f, "  %d %d %d %d\n", s.u, s.r, s.f, s.b);
      }
    }
    NEED(!fclose(f), "cannot write");
    printf("RESULT cert pick: %s cubes\n", av[3]);
    return 0;
  }
  die("unknown mode");
}
