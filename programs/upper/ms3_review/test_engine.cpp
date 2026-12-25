// test_engine.cpp -- structured row operations, dense images, staged writes and coded lists against slow reference versions
#include <random>
#include "engine.h"
int main() {
  startMemGuard();
  buildIndex();
  buildQuad();
  initThreads(10);
  Model M(0);
  std::mt19937_64 rng(7);
  // a random row with density 1/8, 1/2, 7/8
  u64 *a = rowBuf(0), *b = rowBuf(1), *c = rowBuf(2), *d = rowBuf(3);
  int ns = 0, ng = 0;
  for (int it = 0; it < 12; it++) {
    POOL.each(ROWW, 4096, [&](int, size_t i) {
      std::mt19937_64 r(i * 1000003 + it);
      u64 x = r(), y = r(), z = r();
      a[i] = it % 3 == 0 ? x & y & z : it % 3 == 1 ? x : x | y | z;
    });
    u64 n = popRows({a})[0];
    int sys = it & 1, ax = sys ? 2 : 1;
    Tr T = IDT;
    for (int j = 0; j < 3; j++) {
      auto& m = M.moves[rng() % M.moves.size()];
      if (m.ax == ax) T = composeT(m.t, T);
      auto& y = M.sym[rng() % 64];
      if (structured(y.t, sys)) T = composeT(y.t, T);
    }
    // structured operation = general image = slow definition on samples
    zeroRows({b});
    vector<DJob> J(1);
    J[0].dst = b;
    J[0].ops.resize(1);
    makeOp(J[0].ops[0], a, T, sys);
    runDense(J);
    imageRow(c, sys, a, sys, T, n);
    CHECK(!memcmp(b, c, ROWB), "structured operation differs from the general image");
    for (int k = 0; k < 20000; k++) {
      u32 x = rng() % NPI;
      u32 y = slowRank(applyT(T, unrank(x, sys)), sys);
      CHECK((a[x >> 6] >> (x & 63) & 1) == (b[y >> 6] >> (y & 63) & 1), "image differs from the definition");
    }
    ns++;
    // a general transform between the systems, and back
    Tr G = M.sym[rng() % 64].t;
    for (int j = 0; j < 4; j++) G = composeT(M.moves[rng() % M.moves.size()].t, G);
    int to = rng() & 1;
    imageRow(c, to, a, sys, G, n);
    CHECK(popRows({c})[0] == n, "image has another size");
    for (int k = 0; k < 20000; k++) {
      u32 x = rng() % NPI;
      u32 y = slowRank(applyT(G, unrank(x, sys)), to);
      CHECK((a[x >> 6] >> (x & 63) & 1) == (c[y >> 6] >> (y & 63) & 1), "general image differs from the definition");
    }
    imageRow(d, sys, c, to, invertT(G), n);
    CHECK(!memcmp(a, d, ROWB), "image and back");
    ng++;
  }
  printf("structured operations %d, general images %d: all equal\n", ns, ng);
  // coded lists at several densities
  for (double p : {0.9, 0.5, 0.1, 0.02, 0.003, 1e-5, 0.0}) {
    RList L, L2;
    vector<vector<u32>> v(NSEG);
    POOL.each(NSEG, 1, [&](int, size_t s) {
      std::mt19937_64 r(s + 99);
      for (u32 x = segP(s) * NIN; x < segP(s + 1) * NIN; x++)
        if (r() < p * 18446744073709551615.0) v[s].push_back(x);
      if (s == 5) v[s] = {segP(6) * NIN - 1};  // one very long gap
      encodeSeg(L.s[s], v[s].data(), v[s].size(), s);
    });
    std::string f = std::string(getenv("TMPDIR")) + "/ms3_list_test.bin";
    writeList(f, L, 42);
    readList(f, L2, 42);
    POOL.each(NSEG, 1, [&](int, size_t s) {
      vector<u32> w(L2.s[s].n);
      decodeSeg(L2.s[s].d.data(), L2.s[s].n, L2.s[s].r, s, w.data());
      CHECK(w == v[s], "coded list differs");
    });
    printf("list density %g: %.2f bits per element\n", p, L.count() ? L.bytes() * 8.0 / L.count() : 0);
    unlink(f.c_str());
  }
  printf("peak memory %.2f GB\n", footGB());
}
