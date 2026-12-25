// ida.h -- stage 1' solver on raw states: no symmetry, no use of the distance table.  Lower bound = distance of the 8-set a alone to one of the three axes.
#pragma once
#include "stage1.h"
namespace zr {
static vector<u8> axisDist;  // by rank8
static void buildAxisDist(bool say) {
  axisDist.assign(NS8, 255);
  vector<u32> cur, nx;
  for (u32 a : AXIS) axisDist[rank8(a)] = 0, cur.push_back(a);
  for (int d = 0; !cur.empty(); d++) {
    if (say) printf("%s%zu", d ? " " : "pair A on an axis, 8-sets by distance: ", cur.size());
    nx.clear();
    for (u32 a : cur)
      for (int m = 0; m < 63; m++) {
        const u32 b = MVC[m](a);
        u8& e = axisDist[rank8(b)];
        if (e == 255) e = d + 1, nx.push_back(b);
      }
    cur.swap(nx);
  }
  if (say) printf("\n");
  for (u8 d : axisDist) REQ(d != 255, "an 8-set is not reached");
}
struct Ida {
  u8 path[16];
  u64 nodes = 0;
  bool all = false;  // go on after the first solution and call `each`
  std::function<bool(int)> each;
  // Turns of one axis commute: two turns in a row about the same axis are kept only in increasing order of their number, and never both of the same block.
  bool dfs(const Raw1& s, int left, int depth) {
    nodes++;
    if (axisDist[rank8(s.a)] > left) return false;
    if (left == 0) {
      if (!isGoal(s)) return false;
      return each ? each(depth) : true;
    }
    for (int m = 0; m < 63; m++) {
      if (depth) {
        const Move &a = MV[path[depth - 1]], &b = MV[m];
        if (a.ax == b.ax && (m <= path[depth - 1] || (a.lo == b.lo && a.hi == b.hi))) continue;
      }
      path[depth] = m;
      if (dfs(turn(s, m), left - 1, depth + 1)) return true;
    }
    return false;
  }
  int solve(const Raw1& s, int limit) {  // least number of turns, or -1 if more than `limit`
    for (int L = 0; L <= limit; L++)
      if (dfs(s, L, 0)) return L;
    return -1;
  }
};
}  // namespace zr
