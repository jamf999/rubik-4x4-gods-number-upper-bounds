// stage1.h -- stage 1: the F/B colours to one axis with one of the 12 patterns.  Exact distances of all (Q, B), by a plain breadth-first search.
//   Q = spots of a pair of opposite colours, B = spots of the first of them; 735,471 x 70 = 51,482,970 states; goals: 3 axes x 12 patterns.
#pragma once
#include <atomic>
#include "geo.h"
#include "util.h"
using namespace geo;
struct Stage1 {
  const Geo& G;
  std::vector<u32> rank, setOf;  // 8-sets of spots
  u8 r70[256];
  int s70[70];
  std::vector<u8> d;
  std::vector<SetMap> mx;
  explicit Stage1(const Geo& g) : G(g), rank(1 << 24, ~0u) {
    for (u32 v = 0; v < 1u << 24; v++)
      if (__builtin_popcount(v) == 8) rank[v] = setOf.size(), setOf.push_back(v);
    int n = 0;
    for (int v = 0; v < 256; v++)
      if (__builtin_popcount(v) == 4) r70[v] = n, s70[n++] = v;
    for (auto& m : G.mp) mx.push_back(SetMap(m.x));
  }
  static u32 squeeze(u32 q, u32 b) {  // numbers of the elements of b inside q
    u32 o = 0;
    for (int k = 0; q; q &= q - 1, k++)
      if (b & q & -q) o |= 1u << k;
    return o;
  }
  static u32 spread(u32 q, u32 k) {
    u32 o = 0;
    for (; q; q &= q - 1, k >>= 1)
      if (k & 1) o |= q & -q;
    return o;
  }
  size_t at(u32 Q, u32 B) const { return (size_t)rank[Q] * 70 + r70[squeeze(Q, B)]; }
  int dist(u32 Q, u32 B) const { return d[at(Q, B)]; }
  void search(bool say) {
    d.assign(setOf.size() * 70, 255);
    u64 goals = 0;
    for (int r : G.rot)
      for (u32 b : G.P12) {
        u8& x = d[at(Geo::img(G.sym[r].x, G.FB), Geo::img(G.sym[r].x, b))];
        goals += x == 255;
        x = 0;
      }
    u64 all = 0;
    for (int k = 0;; k++) {
      std::atomic<u64> n{0};
      par(setOf.size(), 256, [&](size_t a, size_t b, int) {
        u64 c = 0;
        for (size_t i = a; i < b; i++)
          for (int j = 0; j < 70; j++) {
            if (d[i * 70 + j] != k) continue;
            c++;
            const u32 Q = setOf[i], B = spread(Q, s70[j]);
            for (auto& m : mx) {
              u8& y = d[at(m(Q), m(B))];
              if (y > k + 1) y = k + 1;
            }
          }
        n += c;
      });
      if (!n) break;
      all += n;
      if (say) printf("stage 1, depth %d: %llu states  [%.0f s]\n", k, (u64)n, now());
    }
    NEED(goals == 36 && all == d.size(), "stage 1 search");
  }
};
