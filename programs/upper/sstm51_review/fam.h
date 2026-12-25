// fam.h -- the family sets used by route p12 and by the certificates.
// State: S = the 12 places called low, a centre configuration c = (a, a1, b) = spots of the special pair P, of its first colour, of one other pair,
// and the wing parity p.  START3 = the starts of merged stage 3 seen from any axis X (144 raw states):
//     P on X with one of the 12 patterns of X, the other two pairs on the other two axes, S = LOW or HIGH as seen from X, p = 0.
// F_n(c,p) = { S : some word of at most n of the 36 unit moves takes (S,c,p) to START3 }.
// It is found by meeting in the middle: ball3 = all states within 3 moves of START3 (raw breadth-first search), and all words of at most n-3 moves.
#pragma once
#include "cols.h"

struct Conf { u32 a, a1, b; int p; };
static inline Conf moveConf(const Conf& c, int u) { return {MX[u](c.a), MX[u](c.a1), MX[u](c.b), c.p ^ MV[u].wodd}; }
static inline u64 confKey(const Conf& c) {  // two bits per spot (0: first colour of P, 1: second, 2: pair b, 3: the third pair), then p
  auto spread2 = [](u32 v) { u64 x = v; x = (x | x << 16) & 0x0000ffff0000ffffull; x = (x | x << 8) & 0x00ff00ff00ff00ffull; x = (x | x << 4) & 0x0f0f0f0f0f0f0f0full; x = (x | x << 2) & 0x3333333333333333ull; x = (x | x << 1) & 0x5555555555555555ull; return x; };
  const u32 cc = FULL24 ^ c.a ^ c.b, lo = (c.a & ~c.a1) | cc, hi = c.b | cc;
  return spread2(lo) | spread2(hi) << 1 | (u64)c.p << 48;
}
static bool start3Conf(const Conf& c) { const int X = axisOf(c.a); return X >= 0 && !c.p && axisOf(c.b) >= 0 && inVec(P12ax[X], c.a1); }
static vector<Conf> start3Confs() { vector<Conf> v; for (int X = 0; X < 3; X++) for (u32 f : P12ax[X]) for (int o = 1; o < 3; o++) v.push_back({axisMask(X), f, axisMask((X + o) % 3), 0}); return v; }

struct BallEntry { u32 from, to; };  // range in ballSets
static std::unordered_map<u64, BallEntry> ballOf;
static vector<u32> ballSets;
static u64 famLayer[4];
static void buildFam() {
  buildGeo();
  struct Node { u64 key; Conf c; u32 S; };
  auto less = [](const Node& x, const Node& y) { return x.key != y.key ? x.key < y.key : x.S < y.S; };
  auto same = [](const Node& x, const Node& y) { return x.key == y.key && x.S == y.S; };
  vector<Node> cur, all;
  for (const Conf& c : start3Confs()) for (u32 S : {LOWax[axisOf(c.a)], FULL24 ^ LOWax[axisOf(c.a)]}) { REQ(start3Conf(c), "start"); cur.push_back({confKey(c), c, S}); }
  std::sort(cur.begin(), cur.end(), less);
  REQ(cur.size() == 144 && std::unique(cur.begin(), cur.end(), same) == cur.end(), "144 starts");
  all = cur, famLayer[0] = 144;
  for (int d = 1; d <= 3; d++) {
    vector<Node> nx, fresh, m;
    nx.reserve(cur.size() * 36);
    for (const Node& s : cur) for (int u = 0; u < 36; u++) { const Conf c = moveConf(s.c, u); nx.push_back({confKey(c), c, MW[u](s.S)}); }
    std::sort(nx.begin(), nx.end(), less);
    nx.erase(std::unique(nx.begin(), nx.end(), same), nx.end());
    std::set_difference(nx.begin(), nx.end(), all.begin(), all.end(), std::back_inserter(fresh), less);
    std::merge(all.begin(), all.end(), fresh.begin(), fresh.end(), std::back_inserter(m), less);
    all.swap(m), cur.swap(fresh), famLayer[d] = cur.size();
  }
  for (size_t i = 0; i < all.size();) { size_t j = i; while (j < all.size() && all[j].key == all[i].key) ballSets.push_back(all[j].S), j++; ballOf[all[i].key] = {(u32)i, (u32)j}; i = j; }
}
// OUT |= F_n(c), 3 <= n; returns the number of words tried
static u64 family(const Conf& c0, int n, SetBits& out) {
  struct Rec {
    SetBits& out; int L; int path[8]; u64 words = 0;
    void go(const Conf& c, int d, int lastAx, int lastLay) {
      words++;
      auto it = ballOf.find(confKey(c));
      if (it != ballOf.end()) for (u32 i = it->second.from; i < it->second.to; i++) { u32 S = ballSets[i]; for (int k = d - 1; k >= 0; k--) S = MWinv[path[k]](S); sbPut(out, S); }
      if (d == L) return;
      for (int u = 0; u < 36; u++) { if (MV[u].ax == lastAx && MV[u].lay <= lastLay) continue; path[d] = u; go(moveConf(c, u), d + 1, MV[u].ax, MV[u].lay); }
    }
  } r{out, n - 3, {}, 0};
  REQ(n >= 3 && n <= 10, "family radius");
  r.go(c0, 0, -1, -1);
  return r.words;
}
