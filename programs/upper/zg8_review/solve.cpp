// solve.cpp -- takes full cube positions through stage 1' (at most 7 turns) and stage 2 (at most 8 moves) and writes the moves for replay.py.
//   solve GOODLIST geometry OUT                         coordinates of centre spots and wing places (replay.py builds placed positions from them)
//   solve GOODLIST random N SEED OUT                    positions after 80 random block turns from the solved cube
//   solve GOODLIST deep SAMPLES N SEED OUT              stage 1' states of the last layer (table.cpp), random wings with the right parity, random colours inside pairs
//   solve GOODLIST hard PAIRINGS N SEED OUT             stage 2 starts with the pairings found by attack.cpp (stage 1' has nothing to do)
// Output, one line per position, fields separated by '|':
//   kind | scramble turns or "-" | 24 centre colours, or "-" | wing places of the 24 wings, or "-" | stage 1' turns | turn of the whole cube | stage 2 moves
//        | stage 1' distance, stage 2 distance of the best labelling, legal labellings that finish within 8
#include "goodlist.h"
#include "ida.h"
#include "pairing.h"
using namespace zr;
struct Full {
  P24 col;  // colour of a centre spot: 0, 1 = pair A, 2, 3 = pair B, 4, 5 = pair C
  P24 pos;  // place of wing i (home place i)
};
static Full apply(const Full& f, const P24& c, const P24& w) {
  Full r;
  for (int i = 0; i < 24; i++) r.col[c[i]] = f.col[i], r.pos[i] = w[f.pos[i]];
  return r;
}
static u32 spots(const Full& f, int c1, int c2) {
  u32 r = 0;
  for (int i = 0; i < 24; i++)
    if (f.col[i] == c1 || f.col[i] == c2) r |= 1u << i;
  return r;
}
static Raw1 raw(const Full& f) { return {spots(f, 0, 1), spots(f, 0, 0), spots(f, 2, 3), permParity(f.pos, 24)}; }
static int rotation(int ax, int t) {  // number of the symmetry "whole cube, t quarter turns about axis ax"
  for (int g = 0; g < 48; g++) {
    bool eq = true;
    for (int j = 0; j < 96 && eq; j++) eq = SYMS[g].s[j] == stkIdx(quarter(STK[j].p, ax, t), quarter(STK[j].n, ax, t));
    if (eq) return g;
  }
  fail("rotation");
}
struct Stage2 {
  const Ball& B;
  vector<std::unique_ptr<Reach>> R;  // words of at most 0, 1, 2, 3 moves
  explicit Stage2(const Ball& b) : B(b) {
    for (int l = 0; l <= 3; l++) R.emplace_back(new Reach(b, l));
  }
  // best labelling and its moves; -1 if none within 8.  within8 = number of legal labellings that finish within 8.
  int solve(u32 q, const P24& pos, vector<int>& mv, int& within8, Bits& bits) const {
    Match M;
    for (int e = 0; e < 12; e++) M.x[e] = pos[e], M.y[e] = pos[e + 12];
    vector<u32> L;
    legalSets(M, q & 1, L);
    REQ(L.size() == 2048, "legal sets");
    int best = 99, len = 0;
    u32 S = 0;
    for (u32 s : L) {
      const int d = B.find(s, q);
      if (d >= 0 && d < best) best = d, S = s;
    }
    (*R[3])(q, bits);
    within8 = 0;
    for (u32 s : L) within8 += has(bits, s);
    if (best == 99 && !within8) return -1;
    if (best == 99)
      for (len = 1; len <= 3 && best == 99; len++) {
        if (len < 3) (*R[len])(q, bits);
        else (*R[3])(q, bits);
        for (u32 s : L)
          if (has(bits, s)) {
            best = 5 + len, S = s;
            break;
          }
      }
    REQ(best <= 8, "stage 2 distance");
    mv.clear();
    u32 s = S, c = q;
    if (best > 5) {
      bool found = false;
      for (const Word& w : R[best - 5]->W) {
        const u32 c2 = R[3]->column(q, w), s2 = Reach::img(w.w, S);
        if (B.find(s2, c2) != 5) continue;
        for (int i = 0; i < w.n; i++) mv.push_back(w.m[i]);
        s = s2, c = c2, found = true;
        break;
      }
      REQ(found, "no word to the ball");
    }
    for (int d = B.find(s, c); d > 0; d--) {
      bool ok = false;
      for (int m : MV2) {
        const u32 s2 = MVW[m](s), c2 = qMap(c, MVC[m], MV[m].odd);
        if (B.find(s2, c2) != d - 1) continue;
        mv.push_back(m), s = s2, c = c2, ok = true;
        break;
      }
      REQ(ok, "no way down in the ball");
    }
    REQ(goalCol(c) && (s == LOWW || s == HIGHW) && (int)mv.size() == best, "stage 2 path");
    return best;
  }
};
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  REQ(ac >= 4, "usage: see the head of solve.cpp");
  capMemory(1.9);
  buildGeometry();
  const string mode = av[2];
  if (mode == "geometry") {
    FILE* o = fopen(av[3], "w");
    REQ(o, "cannot write");
    for (int i = 0; i < 24; i++) fprintf(o, "centre %d  %d %d %d  %d %d %d\n", i, STK[CEN[i]].p[0], STK[CEN[i]].p[1], STK[CEN[i]].p[2], STK[CEN[i]].n[0], STK[CEN[i]].n[1], STK[CEN[i]].n[2]);
    for (int i = 0; i < 24; i++) fprintf(o, "wing %d  %d %d %d\n", i, WING[i][0], WING[i][1], WING[i][2]);
    fclose(o);
    return 0;
  }
  buildColumns();
  buildStage1();
  setGood(readGoodList(av[1]));
  buildAxisDist(false);
  int g2z[3][4];  // turns of the whole cube taking axis X to the F/B axis: axis and quarter turns
  g2z[0][0] = rotation(1, 1), g2z[1][0] = rotation(0, 1), g2z[2][0] = -1;
  for (int X = 0; X < 2; X++) REQ(SYC[g2z[X][0]](AXIS[X]) == ZS, "turn of the whole cube");
  const char* rotName[3] = {"Y+", "X+", "-"};

  Ball B;
  getBall(B, 5);
  Stage2 S2(B);
  const size_t N = atol(av[mode == "random" ? 3 : 4]);
  const u64 seed = atoll(av[mode == "random" ? 4 : 5]);
  const char* fn = av[mode == "random" ? 5 : 6];
  struct Job {
    Full f;
    vector<int> scr;
    bool placed;
  };
  vector<Job> J;
  std::mt19937_64 rng(seed);
  Full solved;
  for (int i = 0; i < 24; i++) solved.col[i] = std::array<int, 6>{0, 1, 2, 3, 4, 5}[i / 4], solved.pos[i] = i;
  auto colours = [&](u32 a1, u32 a, u32 b) {  // random splits of b and of the rest into two colours
    P24 c;
    vector<int> vb, vc;
    for (int i = 0; i < 24; i++)
      if (a1 >> i & 1) c[i] = 0;
      else if (a >> i & 1) c[i] = 1;
      else (b >> i & 1 ? vb : vc).push_back(i);
    std::shuffle(vb.begin(), vb.end(), rng), std::shuffle(vc.begin(), vc.end(), rng);
    REQ(vb.size() == 8 && vc.size() == 8, "colours");
    for (int i = 0; i < 8; i++) c[vb[i]] = 2 + i / 4, c[vc[i]] = 4 + i / 4;
    return c;
  };
  if (mode == "random") {
    for (size_t i = 0; i < N; i++) {
      Job j{solved, {}, false};
      for (int k = 0; k < 80; k++) {
        const int m = rng() % 63;
        j.scr.push_back(m), j.f = apply(j.f, MV[m].c, MV[m].w);
      }
      J.push_back(j);
    }
  } else if (mode == "deep") {
    FILE* f = fopen(av[3], "r");
    REQ(f, "cannot read %s", av[3]);
    vector<std::pair<Raw1, int>> in;
    Raw1 s;
    int d, top = 0;
    while (fscanf(f, "%x %x %x %d %d", &s.a, &s.a1, &s.b, &s.p, &d) == 5) in.push_back({s, d}), top = std::max(top, d);
    fclose(f);
    in.erase(std::remove_if(in.begin(), in.end(), [&](auto& x) { return x.second != top; }), in.end());
    std::shuffle(in.begin(), in.end(), rng);
    printf("%zu samples at distance %d\n", in.size(), top);
    for (size_t i = 0; i < std::min(N, in.size()); i++) {
      Job j{solved, {}, true};
      j.f.col = colours(in[i].first.a1, in[i].first.a, in[i].first.b);
      std::shuffle(j.f.pos.begin(), j.f.pos.end(), rng);
      if (permParity(j.f.pos, 24) != in[i].first.p) std::swap(j.f.pos[0], j.f.pos[1]);
      const Raw1 r = raw(j.f);
      REQ(r.a == in[i].first.a && r.a1 == in[i].first.a1 && r.b == in[i].first.b && r.p == in[i].first.p, "placed state");
      J.push_back(j);
    }
  } else if (mode == "hard") {
    FILE* f = fopen(av[3], "r");
    REQ(f, "cannot read %s", av[3]);
    int k, p, v;
    while (fscanf(f, "%d %d %d", &k, &p, &v) == 3) {
      Match M;
      for (int e = 0; e < 12; e++) {
        int x, y;
        REQ(fscanf(f, "%d-%d", &x, &y) == 2, "pairing");
        M.x[e] = x, M.y[e] = y;
      }
      const u32 q = KL.at(k).rep;
      REQ((int)(q & 1) == p, "parity");
      if (labelSign(M.x, M.y) != p) std::swap(M.x[0], M.y[0]);
      int ord[12];
      for (int e = 0; e < 12; e++) ord[e] = e;
      std::shuffle(ord, ord + 12, rng);
      if (permParity(ord, 12)) {}  // (an odd order of the edges acts on both halves: the sign does not change)
      Job j{solved, {}, true};
      j.f.col = colours(qF(q), ZS, qC(q));
      for (int e = 0; e < 12; e++) j.f.pos[e] = M.x[ord[e]], j.f.pos[e + 12] = M.y[ord[e]];
      const Raw1 r = raw(j.f);
      REQ(r.a == ZS && r.a1 == qF(q) && r.b == qC(q) && r.p == p, "placed state");
      J.push_back(j);
      if (J.size() >= N) break;
    }
    fclose(f);
  } else fail("mode");
  vector<string> out(J.size());
  std::atomic<int> h1[10], h2[10], leastWithin(1 << 30);
  for (auto& x : h1) x = 0;
  for (auto& x : h2) x = 0;
  parFor(J.size(), 1, [&](size_t i, int) {
    static thread_local Bits bits(BITW);
    const Job& j = J[i];
    Ida I;
    const Raw1 r = raw(j.f);
    const int d1 = I.solve(r, 7);
    REQ(d1 >= 0, "position %zu needs more than 7 turns in stage 1'", i);
    Full f = j.f;
    string s1;
    for (int k = 0; k < d1; k++) f = apply(f, MV[I.path[k]].c, MV[I.path[k]].w), s1 += (k ? " " : "") + moveName(MV[I.path[k]]);
    int X = -1;
    for (int a = 0; a < 3; a++)
      if (spots(f, 0, 1) == AXIS[a]) X = a;
    REQ(X >= 0, "pair A is not on an axis");
    if (X < 2) f = apply(f, SYMS[g2z[X][0]].c, SYMS[g2z[X][0]].w);
    const Raw1 e = raw(f);
    REQ(e.a == ZS, "axis");
    const u32 q = qOf(e.b, e.a1, e.p);
    REQ(goodCol[q], "the column is not in the list");
    vector<int> mv;
    int w8 = 0;
    const int d2 = S2.solve(q, f.pos, mv, w8, bits);
    REQ(d2 >= 0, "position %zu: no legal labelling finishes stage 2 within 8: the claim is wrong", i);
    string s2, scr, col = "-", pos = "-";
    for (size_t k = 0; k < mv.size(); k++) f = apply(f, MV[mv[k]].c, MV[mv[k]].w), s2 += (k ? " " : "") + moveName(MV[mv[k]]);
    const Raw1 z = raw(f);
    REQ(z.a == ZS && isP12(z.a1) && (z.b == XS || z.b == YS) && z.p == 0, "end of stage 2");
    for (size_t k = 0; k < j.scr.size(); k++) scr += (k ? " " : "") + moveName(MV[j.scr[k]]);
    if (j.placed) {
      scr = "-", col = pos = "";
      for (int k = 0; k < 24; k++) col += (k ? " " : "") + std::to_string(j.f.col[k]), pos += (k ? " " : "") + std::to_string(j.f.pos[k]);
    }
    out[i] = mode + "|" + scr + "|" + col + "|" + pos + "|" + (s1.empty() ? "-" : s1) + "|" + rotName[X] + "|" + (s2.empty() ? "-" : s2) + "|" + std::to_string(d1) + " " + std::to_string(d2) + " " + std::to_string(w8);
    h1[d1]++, h2[d2]++;
    int o = leastWithin;
    while (w8 < o && !leastWithin.compare_exchange_weak(o, w8)) {}
  });
  FILE* o = fopen(fn, "w");
  REQ(o, "cannot write %s", fn);
  for (auto& l : out) fprintf(o, "%s\n", l.c_str());
  fclose(o);
  printf("%zu positions (%s): stage 1' turns:", J.size(), mode.c_str());
  for (int i = 0; i < 10; i++)
    if (h1[i]) printf("  %d: %d", i, h1[i].load());
  printf(";  stage 2 moves:");
  for (int i = 0; i < 10; i++)
    if (h2[i]) printf("  %d: %d", i, h2[i].load());
  printf(";  fewest legal labellings within 8: %d\nSOLVE DONE (%.0f s, peak %.2f GB)\n", leastWithin.load(), secs(), peakBytes / 1e9);
}
