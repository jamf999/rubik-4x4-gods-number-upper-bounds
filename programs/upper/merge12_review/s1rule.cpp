// s1rule.cpp -- stage 1 / stage 1' with a free colour pair, over EVERY colouring of the centres.
//   s1rule METRIC any                 pair A on an axis, any pattern
//   s1rule METRIC p12                 pair A on an axis, pattern in P12 (the original stage 1)
//   s1rule METRIC rule MASK...        pair A on an axis and (pattern outside the closed bad set of the MASKs, or the other two pairs not both on axes)
//          env OUT=file               writes solutions as text lines (used for a sticker replay in the larger recheck)
// d(X, split): exact distance of one colour pair to the pattern goal, all 735,471 x 70 states (breadth-first, costs 1 and 2).
// D(X) = max over the 70 splits.  All 24!/(8!^3 3!) = 1,577,585,295 unordered ways {X1,X2,X3} to give the 24 spots to three
// pairs are listed one by one; the splits are chosen by the scrambler independently, so the pattern goal costs min_i D(X_i).
// Only colourings where that exceeds the plain "any pattern" bound need the second half of the rule: they are searched directly.
#include "com.h"
#include <array>
#include <random>
#include <set>
using namespace std;
static vector<u32> sets8; static vector<u32> rank8;
static u32 pat[70]; static int prank[256];
int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0); memCap(1.9); NEED(ac >= 3, "usage: s1rule METRIC any|p12|rule [MASK...]"); int met = atoi(av[1]); string mode = av[2];
  const u32 AXSET[3] = {M_RL, M_UD, M_FB}; Pos mv[63], sy[48]; for (int m = 0; m < 63; m++) mv[m] = Pos(TURN[m].x); for (int s = 0; s < 48; s++) sy[s] = Pos(SYMM[s].x);
  // the patterns that count as a goal, on the F/B spots, closed under the 16 symmetries of the axis and under swapping the two colours
  set<u32> badset; for (int i = 3; i < ac; i++) { u32 b = strtoul(av[i], 0, 0); NEED(pop(b) == 4 && !(b & ~M_FB), "mask"); for (int s = 0; s < 48; s++) if (sy[s](M_FB) == M_FB) { badset.insert(sy[s](b)); badset.insert(M_FB ^ sy[s](b)); } }
  auto goalPattern = [&](u32 f) { if (mode == "any") return true; if (mode == "p12") return count(M_P12, M_P12 + 12, f) > 0; return !badset.count(f); };
  if (mode == "rule") { printf("bad patterns (%zu):", badset.size()); for (u32 b : badset) printf(" %06x", b); puts(""); for (u32 p : M_P12) NEED(!badset.count(p), "bad set meets P12"); }
  // ranks
  rank8.assign(1 << 24, ~0u); for (u32 m = 0; m < 1u << 24; m++) if (pop(m) == 8) { rank8[m] = sets8.size(); sets8.push_back(m); } NEED(sets8.size() == 735471, "C(24,8)");
  { int n = 0; for (int v = 0; v < 256; v++) { prank[v] = -1; if (pop(v) == 4) { pat[n] = v; prank[v] = n++; } } }
  const size_t NX = sets8.size(); vector<atomic<u8>> d(NX * 70); for (auto& z : d) z.store(255, memory_order_relaxed);
  int ng = 0; for (int a = 0; a < 3; a++) for (int k = 0; k < 70; k++) { u32 y = spread(pat[k], AXSET[a]); int verdict = -1;
      for (int s = 0; s < 48; s++) if (SYMM[s].det == 1 && sy[s](AXSET[a]) == M_FB) { int v = goalPattern(sy[s](y)); NEED(verdict < 0 || verdict == v, "the regrip chosen matters"); verdict = v; }   // all 8 regrips agree
      if (verdict) { d[(size_t)rank8[AXSET[a]] * 70 + k] = 0; ng++; } }
  // breadth-first: for depth k first the cost-2 turns, then the cost-1 turns
  vector<long> layer; for (int k = 0, idle = 0; idle < 3; k++) { atomic<long> n(0);
    for (int c = 2; c >= 1; c--) parfor(NX, 256, [&](size_t x, int) { const atomic<u8>* D = &d[x * 70]; int hit = 0; for (int s = 0; s < 70; s++) hit += D[s].load(memory_order_relaxed) == k; if (!hit) return; if (c == 1) n += hit;
        u32 X = sets8[x]; int sp[8], q = 0; for (u32 m = X; m; m &= m - 1) sp[q++] = __builtin_ctz(m);
        for (int m = 0; m < 63; m++) if (TURN[m].cost[met] == c) { u32 X2 = mv[m](X); atomic<u8>* E = &d[(size_t)rank8[X2] * 70]; u32 lo[16] = {0}, hi[16] = {0}; int im[8]; for (int i = 0; i < 8; i++) im[i] = pop(X2 & ((1u << TURN[m].x[sp[i]]) - 1));
            for (int v = 0; v < 16; v++) for (int i = 0; i < 4; i++) if (v >> i & 1) { lo[v] |= 1u << im[i]; hi[v] |= 1u << im[i + 4]; }
            for (int s = 0; s < 70; s++) if (D[s].load(memory_order_relaxed) == k) { int t = prank[lo[pat[s] & 15] | hi[pat[s] >> 4]]; if (E[t].load(memory_order_relaxed) > k + c) E[t].store(k + c, memory_order_relaxed); } } });
    layer.push_back(n); idle = n ? 0 : idle + 1; }
  long tot = 0; int mx = 0; printf("%s stage 1, goal '%s': %d goal states; layers over (spots, split):", METRIC[met], mode.c_str(), ng); for (size_t k = 0; k < layer.size(); k++) if (layer[k]) { printf(" %ld", layer[k]); tot += layer[k]; mx = k; } printf(" | total %ld, fixed pair max %d  (%.0f s)\n", tot, mx, secs()); NEED(tot == 51482970, "not all states reached");
  // plain distance of the 8-set to an axis = min over its splits of the distance with the goal 'any'; computed on its own here
  vector<u8> plain(1 << 24, 255); { vector<vector<u32>> q(20); for (u32 g : AXSET) { plain[g] = 0; q[0].push_back(g); } for (int k = 0; k < 18; k++) for (size_t i = 0; i < q[k].size(); i++) { u32 s = q[k][i]; if (plain[s] != k) continue; for (int m = 0; m < 63; m++) { u32 t = mv[m](s); int c = k + TURN[m].cost[met]; if (c < plain[t]) { plain[t] = c; q[c].push_back(t); } } } }
  vector<u8> worst(1 << 24, 255); parfor(NX, 4096, [&](size_t x, int) { int w = 0; for (int s = 0; s < 70; s++) w = max(w, (int)d[x * 70 + s]); worst[sets8[x]] = w; });
  { long h[20] = {0}, g[20] = {0}; for (u32 X : sets8) { h[worst[X]]++; g[plain[X]]++; } printf("   per 8-set: worst split"); for (int k = 0; k < 12; k++) printf(" %ld", h[k]); printf(" | any pattern"); for (int k = 0; k < 12; k++) printf(" %ld", g[k]); puts(""); }
  // every unordered colouring: X1 holds spot 0, X2 the lowest spot left
  vector<array<long, 40>> H(THREADS), P(THREADS); for (auto& z : H) z.fill(0); for (auto& z : P) z.fill(0);
  int top = 0; mutex mu; vector<array<u32, 3>> hard; array<u32, 3> wit{0, 0, 0}; int limit = getenv("LIMIT") ? atoi(getenv("LIMIT")) : 8;   // colourings with min D >= limit are kept
  vector<u32> first; for (u32 X : sets8) if (X & 1) first.push_back(X);
  parfor(first.size(), 64, [&](size_t i, int t) { u32 X = first[i], R = ALL24 ^ X; int pl[16], n = 0; for (u32 m = R; m; m &= m - 1) pl[n++] = __builtin_ctz(m); u32 A[256], B[256]; for (int v = 0; v < 256; v++) { A[v] = B[v] = 0; for (int k = 0; k < 8; k++) if (v >> k & 1) { A[v] |= 1u << pl[k]; B[v] |= 1u << pl[k + 8]; } }
    int wx = worst[X], px = plain[X]; for (u32 v = 1; v < 65536; v += 2) if (pop(v) == 8) { u32 Y = A[v & 255] | B[v >> 8], Z = R ^ Y; int w = min(wx, min<int>(worst[Y], worst[Z])), p = min(px, min<int>(plain[Y], plain[Z])); H[t][w]++; P[t][p]++;
        if (w >= limit) { lock_guard<mutex> l(mu); hard.push_back({X, Y, Z}); } if (p >= 7 && !wit[0]) { lock_guard<mutex> l(mu); if (!wit[0]) wit = {X, Y, Z}; } } });
  long all = 0; printf("free colour pair, all colourings: min over the pairs of the pattern goal:"); for (int k = 0; k < 20; k++) { long s = 0; for (auto& z : H) s += z[k]; all += s; if (s) { printf(" %d:%ld", k, s); top = k; } } printf(" | total %ld\n", all); NEED(all == 1577585295, "colouring count");
  int topP = 0; printf("free colour pair, all colourings: any pattern:"); for (int k = 0; k < 20; k++) { long s = 0; for (auto& z : P) s += z[k]; if (s) { printf(" %d:%ld", k, s); topP = k; } } printf("  (%.0f s)\n", secs());
  if (wit[0]) printf("witness: every pair needs at least 7 to reach any axis: %06x %06x %06x (%d %d %d)\n", wit[0], wit[1], wit[2], plain[wit[0]], plain[wit[1]], plain[wit[2]]);
  FILE* out = getenv("OUT") ? fopen(getenv("OUT"), "w") : 0; auto idx = [&](u32 X, u32 y) { return (size_t)rank8[X] * 70 + prank[pack(y, X)]; };
  auto onax = [&](u32 s) { return s == M_RL || s == M_UD || s == M_FB; };
  int finalMax = top;
  if (mode == "rule") {
    // second half of the rule, for the colourings where no pair reaches a good pattern within topP for its worst split
    sort(hard.begin(), hard.end()); long okc = 0, badc = 0, pairsOk = 0; long nodes = 0; vector<int> path;
    auto dfs = [&](auto&& self, u32 a, u32 b, u32 c, int left) -> bool { nodes++; if (onax(a) && !(onax(b) && onax(c))) return true;
      for (int m = 0; m < 63; m++) { int k = left - TURN[m].cost[met]; if (k < 0 || plain[mv[m](a)] > k) continue; path.push_back(m); if (self(self, mv[m](a), mv[m](b), mv[m](c), k)) return true; path.pop_back(); } return false; };
    for (auto& h : hard) { int good = 0; for (int i = 0; i < 3; i++) { path.clear(); if (dfs(dfs, h[i], h[(i + 1) % 3], h[(i + 2) % 3], topP)) { if (!good && out) { fprintf(out, "RULE2 %u %u %u %d", h[0], h[1], h[2], i); for (int m : path) fprintf(out, " %d", m); fputs("\n", out); } good++; } } pairsOk += good; (good ? okc : badc)++; }
    printf("colourings where every pair may need more than %d for a good pattern: %zu; of these %ld have a pair that reaches an axis within %d with the other two not both on axes, %ld do not (%ld pairs work, %ld nodes)\n", limit - 1, hard.size(), okc, topP, badc, pairsOk, nodes);
    NEED(limit == topP + 1, "set LIMIT to %d", topP + 1); finalMax = badc ? topP + 1 : topP; }
  printf("RESULT %s stage 1 goal '%s', free colour pair: maximum %d%s\n", METRIC[met], mode.c_str(), finalMax, mode == "rule" ? (finalMax == topP ? " (attained: the witness needs that much for any axis at all)" : " or more") : "");
  // random and deep colourings with explicit solutions, for the sticker replay
  if (out) { mt19937_64 rng(1812); auto emit = [&](u32 X[3], u32 y[3]) { int bi = 0, bd = 99; for (int i = 0; i < 3; i++) { int v = d[idx(X[i], y[i])]; if (v < bd) bd = v, bi = i; } if (bd > finalMax) return;
        fprintf(out, "TABLE %u %u %u %u %u %u %d %d", X[0], y[0], X[1], y[1], X[2], y[2], bi, bd); u32 a = X[bi], b = y[bi]; int k = bd; while (k) { bool f = false; for (int m = 0; m < 63 && !f; m++) { int c = TURN[m].cost[met]; if (c <= k && d[idx(mv[m](a), mv[m](b))] == k - c) { a = mv[m](a); b = mv[m](b); k -= c; fprintf(out, " %d", m); f = true; } } NEED(f, "descent"); } fputs("\n", out); };
    vector<int> s(24); for (int i = 0; i < 24; i++) s[i] = i; for (int n = 0; n < 3000; n++) { shuffle(s.begin(), s.end(), rng); u32 X[3] = {0, 0, 0}, y[3] = {0, 0, 0}; for (int i = 0; i < 24; i++) { X[i / 8] |= 1u << s[i]; if (i % 8 < 4) y[i / 8] |= 1u << s[i]; } emit(X, y); }
    if (wit[0]) for (int n = 0; n < 200; n++) { u32 y[3]; for (int i = 0; i < 3; i++) y[i] = spread(pat[rng() % 70], wit[i]); emit(wit.data(), y); }
    fclose(out); }
  printf("done, %.0f s, peak %.2f GB\n", secs(), memPeak / 1e9);
}
