// check_geom.cpp -- point 1 of the review: definitions.  Light (1 s).
//   check_geom MAPFILE
//  1. my geometry: facts about the 63 block turns, the compounds, the stage 2 and stage 3 move sets;
//  2. completeness of the stage 2 move set: every block turn followed by every turn of the cube that keeps the F/B spots is one of the 47 moves followed by
//     a turn that keeps the F/B spots;
//  3. ../up4.h (used by the author's programs): the only numbering that matches all 63 moves; LOW, the pairs, the 12 patterns, the four compounds;
//     the author's goals of stage 2 = mine;
//  4. ../btm49_review/geo.h (used by the review of merged stage 3): the same comparison;
//  5. the end states of stage 2 are exactly the start states of merged stage 3.
//  Writes my spot -> up4 spot and my wing place -> up4 wing place to MAPFILE.
#include "../up4.h"
#include "../btm49_review/geo.h"
#include "geom.h"
using zr::MV;
using zr::P24;

// all bijections f of 24 places with f(a_k(i)) = b_k(f(i)) for all k
static std::vector<P24> intertwiners(const std::vector<P24>& a, const std::vector<P24>& b) {
  std::vector<P24> out;
  for (int seed = 0; seed < 24; seed++) {
    int f[24];
    std::fill(f, f + 24, -1);
    f[0] = seed;
    std::vector<int> q{0};
    bool ok = true;
    for (size_t h = 0; h < q.size() && ok; h++)
      for (size_t k = 0; k < a.size() && ok; k++) {
        const int i = a[k][q[h]], v = b[k][f[q[h]]];
        if (f[i] < 0) f[i] = v, q.push_back(i);
        else ok = f[i] == v;
      }
    if (!ok || q.size() != 24) continue;
    uint32_t seen = 0;
    P24 r;
    for (int i = 0; i < 24; i++) seen |= 1u << f[i], r[i] = f[i];
    if (seen == zr::FULL) out.push_back(r);
  }
  return out;
}
static P24 arr(const uint8_t* p) {
  P24 r;
  std::copy(p, p + 24, r.begin());
  return r;
}
static uint32_t mapSet(const P24& f, uint32_t s) {
  uint32_t r = 0;
  for (; s; s &= s - 1) r |= 1u << f[__builtin_ctz(s)];
  return r;
}

int main(int ac, char** av) {
  zr::capMemory(0.5);
  REQ(ac == 2, "usage: check_geom MAPFILE");
  zr::buildGeometry();
  using namespace zr;
  int oddMoves = 0;
  for (int m = 0; m < 63; m++) {
    int inner = 0;
    for (int l = MV[m].lo; l <= MV[m].hi; l++) inner ^= l == 1 || l == 2;
    REQ(MV[m].odd == (MV[m].t != 2 && inner), "wing parity of %s", moveName(MV[m]).c_str());
    oddMoves += MV[m].odd;
  }
  for (int m = 63; m < 67; m++) REQ(MV[m].odd == 0, "a compound is odd");
  int plain = 0;
  for (int m : MV2) plain += !MV[m].comp;
  printf("geometry: 63 block turns (%d odd on the wings), 4 compounds; stage 2 uses %zu moves (%d block turns + 4), stage 3 uses %zu; 12 patterns:", oddMoves, MV2.size(), plain, MV3.size());
  for (u32 p : P12) printf(" %02x", p);
  printf("\n");
  // 2. completeness of the 47 moves
  auto key = [](const P24& c, const P24& w) { return std::make_pair(c, w); };
  std::set<std::pair<P24, P24>> have;
  vector<int> rz;
  for (int g : SYZ)
    if (SYMS[g].det == 1) rz.push_back(g);
  REQ(rz.size() == 8, "turns that keep the F/B axis");
  for (int m : MV2)
    for (int g : rz) have.insert(key(then(MV[m].c, SYMS[g].c), then(MV[m].w, SYMS[g].w)));
  for (int g : rz) have.insert(key(SYMS[g].c, SYMS[g].w));
  int kept = 0;
  for (int m = 0; m < 63; m++)
    for (int g = 0; g < 48; g++) {
      if (SYMS[g].det != 1) continue;
      P24 c = then(MV[m].c, SYMS[g].c), w = then(MV[m].w, SYMS[g].w);
      if (SetMap(c)(ZS) != ZS) continue;
      kept++;
      REQ(have.count(key(c, w)), "a block turn with a regrip keeps F/B but is not in the stage 2 set: %s", moveName(MV[m]).c_str());
    }
  printf("completeness: %d pairs (block turn, turn of the cube) keep the F/B spots; all are stage 2 moves followed by a turn that keeps F/B\n", kept);

  // 3. up4.h
  auto up4Move = [&](int ax, int lo, int hi, int t) {
    for (int i = 0; i < NBM; i++)
      if (BMV[i].ax == ax && BMV[i].i == lo && BMV[i].j == hi && BMV[i].t == t) return i;
    fail("up4 move");
  };
  int solutions = 0;
  P24 fc{}, fw{};
  int sgSol = 0;
  for (int sg = 0; sg < 8; sg++) {  // the direction of the quarter turns may differ on each axis
    vector<P24> a, b, aw, bw;
    for (int m = 0; m < 63; m++) {
      const int t = sg >> MV[m].ax & 1 ? 4 - MV[m].t : MV[m].t, i = up4Move(MV[m].ax, MV[m].lo, MV[m].hi, t);
      a.push_back(MV[m].c), b.push_back(arr(BMV[i].x)), aw.push_back(MV[m].w), bw.push_back(arr(BMV[i].w));
    }
    auto x = intertwiners(a, b), y = intertwiners(aw, bw);
    if (x.size() && y.size()) {
      REQ(x.size() == 1 && y.size() == 1, "more than one numbering");
      solutions++, fc = x[0], fw = y[0], sgSol = sg;
    }
  }
  REQ(solutions == 1, "%d ways to match up4.h", solutions);
  u32 up4Low = 0, up4FB = 0, up4UD = 0, up4RL = 0, up4B = 0;
  for (int i = 0; i < 24; i++) {
    if (WCLASS[i] == 0) up4Low |= 1u << i;
    if (FACE[i] >= 4) up4FB |= 1u << i;
    if (FACE[i] == 4) up4B |= 1u << i;
    if (FACE[i] == 2 || FACE[i] == 3) up4UD |= 1u << i;
    if (FACE[i] < 2) up4RL |= 1u << i;
  }
  REQ(mapSet(fc, ZS) == up4FB && mapSet(fc, YS) == up4UD && mapSet(fc, XS) == up4RL, "axes in up4.h");
  const u32 lowImg = mapSet(fw, LOWW);
  REQ(lowImg == up4Low || lowImg == (FULL ^ up4Low), "LOW in up4.h");
  for (int i = 0; i < 24; i++) REQ(PARTNER[fw[i]] == fw[(i + 12) % 24], "pairs in up4.h");
  // the author's 12 patterns: closure of the B face under H2 (stages.cpp), here computed on up4's own tables
  std::set<u32> pat{up4B};
  for (bool more = true; more;) {
    const size_t n = pat.size();
    for (u32 q : vector<u32>(pat.begin(), pat.end()))
      for (int i = 0; i < NBM; i++)
        if (BMV[i].t == 2 || (BMV[i].i == BMV[i].j && (BMV[i].i == 0 || BMV[i].i == 3) && BMV[i].ax != 2)) pat.insert(mapSet(arr(BMV[i].x), q));
    more = pat.size() > n;
  }
  std::set<u32> mine;
  for (u32 q : P12) mine.insert(mapSet(fc, q));
  REQ(pat == mine, "the 12 patterns differ from up4's");
  // moves of ext47 in up4 numbering: the author's rule (43 block moves that keep the F/B spots + layers 0 and 3 of L/R and D/U turned the same way)
  int same = 0;
  for (int i = 0; i < NBM; i++) {
    const bool theirs = mapSet(arr(BMV[i].x), up4FB) == up4FB;
    const int t = sgSol >> BMV[i].ax & 1 ? 4 - BMV[i].t : BMV[i].t;
    const int me = blockId(BMV[i].ax, BMV[i].i, BMV[i].j, t);
    REQ(theirs == (std::find(MV2.begin(), MV2.end(), me) != MV2.end()), "stage 2 sets differ at up4 move %d", i);
    same += theirs;
  }
  for (int ax = 0; ax < 2; ax++)
    for (int t = 1; t < 4; t += 2) {
      const int a = up4Move(ax, 0, 0, t), b = up4Move(ax, 3, 3, t);
      const P24 cx = then(arr(BMV[a].x), arr(BMV[b].x)), cw = then(arr(BMV[a].w), arr(BMV[b].w));
      int hit = 0;
      for (int m = 63; m < 67; m++) {
        bool eq = true;
        for (int i = 0; i < 24; i++) eq &= cx[fc[i]] == fc[MV[m].c[i]] && cw[fw[i]] == fw[MV[m].w[i]];
        hit += eq;
      }
      REQ(hit == 1, "a compound of s2common.h is not one of mine");
    }
  printf("up4.h: exactly one numbering matches all 63 block moves (turn directions %s%s%s); LOW is the author's %s; pairs, axes, the 12 patterns, the %d + 4 stage 2 moves agree\n",
         sgSol & 1 ? "-" : "+", sgSol & 2 ? "-" : "+", sgSol & 4 ? "-" : "+", lowImg == up4Low ? "LOW" : "HIGH", same);
  FILE* f = fopen(av[1], "w");
  REQ(f, "cannot write %s", av[1]);
  for (int i = 0; i < 24; i++) fprintf(f, "%d%c", fc[i], i == 23 ? '\n' : ' ');
  for (int i = 0; i < 24; i++) fprintf(f, "%d%c", fw[i], i == 23 ? '\n' : ' ');
  fclose(f);

  // 4. btm49_review/geo.h
  geo::Geo G;
  int sol2 = 0;
  P24 gc{}, gw{};
  for (int sg = 0; sg < 8; sg++) {
    vector<P24> a, b, aw, bw;
    for (int m = 0; m < 63; m++) {
      const int t = sg >> MV[m].ax & 1 ? 4 - MV[m].t : MV[m].t, i = G.moveIndex(MV[m].ax, MV[m].lo, MV[m].hi, t);
      a.push_back(MV[m].c), b.push_back(arr(G.mp[i].x)), aw.push_back(MV[m].w), bw.push_back(arr(G.mp[i].w));
    }
    auto x = intertwiners(a, b), y = intertwiners(aw, bw);
    if (x.size() && y.size()) REQ(x.size() == 1 && y.size() == 1, "numbering"), sol2++, gc = x[0], gw = y[0];
  }
  REQ(sol2 == 1, "%d ways to match geo.h", sol2);
  REQ(mapSet(gc, ZS) == G.FB && mapSet(gc, YS) == G.UD && mapSet(gc, XS) == G.RL, "axes in geo.h");
  const u32 l2 = mapSet(gw, LOWW);
  REQ(l2 == G.LOW || l2 == G.HIGH, "LOW in geo.h");
  std::set<u32> p2(G.P12.begin(), G.P12.end()), m2;
  for (u32 q : P12) m2.insert(mapSet(gc, q));
  REQ(p2 == m2 && p2.size() == 12, "patterns in geo.h");
  for (int i = 0; i < 24; i++) REQ(G.partner[gw[i]] == gw[(i + 12) % 24], "pairs in geo.h");
  printf("btm49_review/geo.h: exactly one numbering; same axes, LOW (the author's %s), pairs and 12 patterns\n", l2 == G.LOW ? "LOW" : "HIGH");

  // 5. hand-off.  Stage 2 goals: S in {LOW, HIGH}, C in {R/L spots, U/D spots}, F in the 12 patterns, wing parity 0.
  //    Merged stage 3 (s3model.h): low wing of a pair at lo[i], its high wing at hi[P[i]], P even; u = any 4 of the U/D spots, r = any 4 of the R/L spots, f = one of the 12
  //    patterns, b = 0 or 1.  (a) every goal goes to (LOW, U/D) by a turn of the cube and an exchange of all 12 names; (b) then P is even iff the wing parity is 0.
  int types = 0;
  for (u32 S : {LOWW, HIGHW})
    for (u32 C : {XS, YS}) {
      bool ok = false;
      for (int g : rz)
        for (int ex = 0; ex < 2 && !ok; ex++) {
          const u32 s2 = SYW[g](S) ^ (ex ? FULL : 0), c2 = SYC[g](C);
          bool pats = true;
          for (u32 q : P12) pats &= isP12(SYC[g](q));
          ok = s2 == LOWW && c2 == YS && pats;
        }
      REQ(ok, "a stage 2 goal type is not a stage 3 start");
      types++;
    }
  // turns of the cube: even on the wing places; an even number of LOW places goes to HIGH (so a regrip keeps "legal" labellings legal)
  for (auto& y : SYMS)
    if (y.det == 1) {
      int n = 0;
      for (int i = 0; i < 12; i++) n += y.w[i] >= 12;
      REQ(n % 2 == 0 && permParity(y.w, 24) == 0, "a turn of the cube changes legality");
    }
  std::mt19937 rng(1);
  for (int it = 0; it < 200000; it++) {  // (b) sgn(wing permutation) = sgn(P) when the low wings are on LOW, all pairings by chance
    u8 a[12], h[12], s[12], t[12], P[12];
    for (int i = 0; i < 12; i++) a[i] = h[i] = i;
    std::shuffle(a, a + 12, rng), std::shuffle(h, h + 12, rng);
    for (int e = 0; e < 12; e++) s[e] = a[e], t[e] = 12 + h[e], P[a[e]] = h[e];  // edge e: low wing at a[e], high wing at 12 + h[e]
    REQ(labelSign(s, t) == permParity(P, 12), "parity of P");
  }
  printf("hand-off: %d goal types of stage 2, each is a start of merged stage 3 after a turn of the cube and an exchange of all 12 names; P is even iff the wing parity is 0 (200,000 pairings)\n", types);
  printf("CHECK_GEOM PASSED (%.1f s)\n", secs());
}
