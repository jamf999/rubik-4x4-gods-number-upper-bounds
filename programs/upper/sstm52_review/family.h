// family.h -- wings-only stage 2' with all 36 unit moves.  State: S (low wing set), centre configuration (a, a1, b) = spots of the special pair P, of
// its first colour, of one other pair, and wing parity p.  Goals (merged stage 3 starts, 144 raw states): P on any axis X with one of the 12
// patterns of that axis, the other pairs on the other two axes, S = LOW or HIGH as seen from X, p = 0.
#pragma once
#include "pairing.h"
#include "columns.h"
struct Cfg { u32 a, a1, b; u8 p; };
static SetRank<8>* RB;
static u32 LOWX[3];
static inline u64 cfgKey(const Cfg& c) { return (((u64)(*RB)(c.a) << 8 | squeeze(c.a1, c.a)) << 16 | squeeze(c.b, ALL24 ^ c.a)) << 1 | c.p; }
static inline Cfg cfgOf(u64 k) { Cfg c; c.p = k & 1; c.a = RB->set[k >> 25]; c.b = spread(k >> 1 & 0xffff, ALL24 ^ c.a); c.a1 = spread(k >> 17 & 0xff, c.a); return c; }
static inline Cfg moved(const Cfg& c, const Im& m, int odd) { return {m(c.a), m(c.a1), m(c.b), (u8)(c.p ^ odd)}; }
struct FS { u64 k; u32 S; bool operator<(const FS& o) const { return k != o.k ? k < o.k : S < o.S; } bool operator==(const FS& o) const { return k == o.k && S == o.S; } };
static vector<FS> ball3;                       // states within 3 of a goal, sorted
static std::unordered_map<u64, std::pair<u32, u32>> ballAt;  // configuration -> range in ball3
static u64 ballSize[4];
static bool isStart3(const Cfg& c, u32 S) {    // is (S, c) a goal?
  const int X = axisOfMask(c.a);
  return X >= 0 && c.p == 0 && axisOfMask(c.b) >= 0 && contains(PATX[X], c.a1) && (S == LOWX[X] || S == (ALL24 ^ LOWX[X]));
}
static void buildBall3() {
  RB = new SetRank<8>;
  for (int g = 0; g < 48; g++) LOWX[axisOfMask(GC[g](AXS[2]))] = 0;
  for (int g = 0; g < 48; g++) { const int X = axisOfMask(GC[g](AXS[2])); const u32 L = GW[g](LOWS); if (!LOWX[X]) LOWX[X] = L; NEED(L == LOWX[X] || L == (ALL24 ^ LOWX[X]), "LOW of an axis"); }
  vector<FS> cur, all;
  for (int X = 0; X < 3; X++) for (u32 F : PATX[X]) for (int o = 1; o < 3; o++) for (int h = 0; h < 2; h++) {
    Cfg c{AXS[X], F, AXS[(X + o) % 3], 0};
    u32 S = h ? ALL24 ^ LOWX[X] : LOWX[X];
    NEED(isStart3(c, S), "goal test");
    cur.push_back({cfgKey(c), S});
  }
  std::sort(cur.begin(), cur.end());
  NEED(cur.size() == 144 && std::unique(cur.begin(), cur.end()) == cur.end(), "144 goals");
  all = cur, ballSize[0] = 144;
  for (int d = 1; d <= 3; d++) {
    vector<FS> nx;
    u64 last = ~0ull, img[36];
    for (auto& s : cur) {
      if (s.k != last) { const Cfg c = cfgOf(s.k); for (int u = 0; u < 36; u++) img[u] = cfgKey(moved(c, UC[u], TU[u].wodd)); last = s.k; }
      for (int u = 0; u < 36; u++) nx.push_back({img[u], UW[u](s.S)});
    }
    std::sort(nx.begin(), nx.end());
    nx.erase(std::unique(nx.begin(), nx.end()), nx.end());
    cur.clear();
    std::set_difference(nx.begin(), nx.end(), all.begin(), all.end(), std::back_inserter(cur));
    vector<FS> m;
    std::merge(all.begin(), all.end(), cur.begin(), cur.end(), std::back_inserter(m));
    all.swap(m);
    ballSize[d] = all.size();
  }
  ball3.swap(all);
  for (u32 i = 0; i < ball3.size();) { u32 j = i; while (j < ball3.size() && ball3[j].k == ball3[i].k) j++; ballAt[ball3[i].k] = {i, j}; i = j; }
}
static vector<Word> W36;                      // canonical words of the 36 unit moves, by cost
static vector<int> ALLMV;
static void buildWords36(int L) { ALLMV.clear(); for (int u = 0; u < 36; u++) ALLMV.push_back(u); W36 = wordsUpTo(ALLMV, L); }
// B |= { S : (S, c) is within n moves of a goal }, 3 <= n <= 3 + longest word
static void reachFamily(const Cfg& c, int n, Bits& B) {
  for (auto& w : W36) {
    if (w.n > n - 3) break;
    Cfg d = c;
    for (int k = 0; k < w.n; k++) d = moved(d, UC[w.m[k]], TU[w.m[k]].wodd);
    auto it = ballAt.find(cfgKey(d));
    if (it == ballAt.end()) continue;
    const Im f(inverseOf(wordOn(w, true)).data());
    for (u32 i = it->second.first; i < it->second.second; i++) put(B, f(ball3[i].S));
  }
}
