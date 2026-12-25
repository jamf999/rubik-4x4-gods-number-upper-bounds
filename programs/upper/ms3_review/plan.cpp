// plan.cpp -- sizes of the blocks and of the push lists (no search): plan <metric> <compounds> <H>
#include "blocks.h"
int main(int ac, char** av) {
  int met = atoi(av[1]), comp = atoi(av[2]), H = atoi(av[3]);
  buildIndex();
  buildQuad();
  POOL.start(10);
  double t0 = nowS();
  Model M(met, comp);
  Space S(M);
  printf("model and classes %.1f s\n", nowS() - t0);
  for (int ax = 1; ax <= 2; ax++) {
    t0 = nowS();
    auto B = makeBlocks(S, ax, ax - 1);
    size_t rows = 0, base = 0, sr = 0, fr = 0, mx = 0, mb = 0, ms = 0;
    for (auto& b : B) {
      rows += b.rows.size();
      base += b.base.size();
      sr += b.srep.size();
      fr += b.frow.size();
      mb = std::max(mb, b.base.size());
      ms = std::max(ms, b.srep.size());
      mx = std::max(mx, b.base.size() + std::max(b.srep.size(), b.frow.size()));
    }
    printf("axis %d: %zu blocks, rows %zu, base rows %zu (max %zu), reps %zu (max %zu), final rows %zu; most bitmaps in a block %zu  (%.1f s)\n", ax, B.size(), rows, base, mb, sr, ms, fr, mx, nowS() - t0);
    t0 = nowS();
    vector<std::pair<int, int>> w;
    for (size_t i = 0; i < B.size(); i++)
      for (int s : B[i].srep) w.push_back({(int)i, s});
    std::atomic<u64> lit(0), rest(0), restAll(0);
    std::atomic<u64> src(0), chain(0), chainS(0);
    u64 mxr = 0;
    std::mutex mu;
    POOL.each(w.size(), 1, [&](int, size_t i) {
      u32 x = B[w[i].first].base[w[i].second];
      Plan p = makePlan(S, x, ax, H);
      for (auto& l : p.lit) lit += l.size();
      rest += p.rest.size();
      restAll += p.restAll;
      auto st = S.stab(x);
      for (int s : doublingChain(S, st, ax - 1)) structured(M.sym[s].t, ax - 1) ? chainS++ : chain++;
      std::lock_guard<std::mutex> l(mu);
      mxr = std::max<u64>(mxr, p.rest.size());
    });
    printf("   pushes of whole rows: literal %llu, last level %llu of %llu (at most %llu in a row); closing steps: %llu general, %llu structured  (%.1f s)\n", (u64)lit, (u64)rest, (u64)restAll, mxr, (u64)chain, (u64)chainS, nowS() - t0);
  }
}
