// raw.h -- stage 1' without tables, symmetry or classes: raw centre configurations as 49-bit keys (fam.h: confKey), a ball around a goal set found by plain
// breadth-first search, and all words from the other side.  Used to check scan.cpp and to find real words for the replays.
#pragma once
#include "fam.h"
static u64 KT[36][4][4096];
static void buildKeys() {
  buildGeo();
  for (int u = 0; u < 36; u++) for (int j = 0; j < 4; j++) for (int v = 0; v < 4096; v++) {
    u64 r = 0;
    for (int i = 0; i < 6; i++) r |= (u64)(v >> (2 * i) & 3) << (2 * MV[u].x[6 * j + i]);
    KT[u][j][v] = r;
  }
}
static inline u64 mvKey(u64 k, int u) { return KT[u][0][k & 4095] | KT[u][1][k >> 12 & 4095] | KT[u][2][k >> 24 & 4095] | KT[u][3][k >> 36 & 4095] | ((k >> 48 ^ (u64)MV[u].wodd) & 1) << 48; }
static Conf ofKey(u64 k) {
  Conf c{0, 0, 0, (int)(k >> 48 & 1)};
  for (int i = 0; i < 24; i++) { const int v = k >> (2 * i) & 3; if (v < 2) c.a |= 1u << i; if (v == 0) c.a1 |= 1u << i; if (v == 2) c.b |= 1u << i; }
  return c;
}
static inline u64 mix(u64 k) { k *= 0x9e3779b97f4a7c15ull; return k ^ k >> 29; }

struct RawBall {
  static const int NP = 64;       // parts by hash
  int D = -1;
  vector<u64> all[NP];            // key << 4 | distance, sorted
  vector<u64> filt, layers;       // filter of 2^32 bits; layer sizes
  static int part(u64 h) { return h >> 58; }
  static u64 fbit(u64 h) { return h >> 20 & 0xffffffffull; }
  void build(const vector<u64>& goals, int depth) {
    vector<u64> cur[NP];
    for (u64 k : goals) cur[part(mix(k))].push_back(k);
    size_t n = 0;
    for (int q = 0; q < NP; q++) { std::sort(cur[q].begin(), cur[q].end()); REQ(std::adjacent_find(cur[q].begin(), cur[q].end()) == cur[q].end(), "goals are listed twice"); for (u64 k : cur[q]) all[q].push_back(k << 4); n += cur[q].size(); }
    layers = {n}, D = depth;
    for (int d = 1; d <= depth; d++) {
      vector<u64> nx[NP];
      const int G = n * 36 > 60000000 ? 8 : 1, W = NP / G;  // parts are made in G groups, to keep the lists short
      for (int g = 0; g < G; g++) {
        vector<vector<vector<u64>>> bk(nThreads(), vector<vector<u64>>(W));
        parallel(NP, 1, [&](size_t q, int t) { for (u64 k : cur[q]) for (int u = 0; u < 36; u++) { const u64 m = mvKey(k, u); const int r = part(mix(m)); if (r / W == g) bk[t][r % W].push_back(m); } });
        parallel(W, 1, [&](size_t i, int) {
          const int q = g * W + i;
          vector<u64> v;
          for (auto& b : bk) v.insert(v.end(), b[i].begin(), b[i].end()), vector<u64>().swap(b[i]);
          std::sort(v.begin(), v.end()), v.erase(std::unique(v.begin(), v.end()), v.end());
          size_t j = 0;
          for (u64 k : v) { while (j < all[q].size() && all[q][j] >> 4 < k) j++; if (j == all[q].size() || all[q][j] >> 4 != k) nx[q].push_back(k); }
          nx[q].shrink_to_fit();
        });
      }
      std::atomic<size_t> cnt(0);
      parallel(NP, 1, [&](size_t q, int) {
        const size_t m = all[q].size();
        all[q].reserve(m + nx[q].size());
        for (u64 k : nx[q]) all[q].push_back(k << 4 | d);
        std::inplace_merge(all[q].begin(), all[q].begin() + m, all[q].end());
        cnt += nx[q].size(), cur[q].swap(nx[q]), vector<u64>().swap(nx[q]);
        if (d == depth) vector<u64>().swap(cur[q]);  // the last layer is not needed twice
      });
      layers.push_back(n = cnt);
    }
    filt.assign((size_t)1 << 26, 0);
    for (auto& v : all) for (u64 x : v) { const u64 b = fbit(mix(x >> 4)); filt[b >> 6] |= 1ull << (b & 63); }
  }
  int dist(u64 k) const {  // -1: more than D
    const u64 h = mix(k), b = fbit(h);
    if (!(filt[b >> 6] >> (b & 63) & 1)) return -1;
    const vector<u64>& v = all[part(h)];
    const auto it = std::lower_bound(v.begin(), v.end(), k << 4);
    return it != v.end() && *it >> 4 == k ? (int)(*it & 15) : -1;
  }
  // a word of exactly L moves (turns about one axis in increasing layer order) from k into the ball; path = the word
  bool reach(u64 k, int L, vector<u8>& path, int lastAx = -1, int lastLay = -1) const {
    if (!L) return dist(k) >= 0;
    for (int u = 0; u < 36; u++) {
      if (MV[u].ax == lastAx && MV[u].lay <= lastLay) continue;
      path.push_back(u);
      if (reach(mvKey(k, u), L - 1, path, MV[u].ax, MV[u].lay)) return true;
      path.pop_back();
    }
    return false;
  }
  // exact distance if it is at most maxD, else -1; path = a shortest word to a goal
  int exact(u64 k, int maxD, vector<u8>& path) const {
    path.clear();
    int d = dist(k), L = 0;
    while (d < 0 && ++L + D <= maxD) if (reach(k, L, path)) { for (u8 u : path) k = mvKey(k, u); d = dist(k); }
    if (d < 0 || (int)path.size() + d > maxD) { path.clear(); return -1; }
    const int total = path.size() + d;
    while (d > 0) { bool ok = false; for (int u = 0; u < 36 && !ok; u++) { const u64 m = mvKey(k, u); if (dist(m) == d - 1) path.push_back(u), k = m, d--, ok = true; } REQ(ok, "no way down"); }
    return total;
  }
};
