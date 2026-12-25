// zcol.cpp -- which stage 2 start columns are good at depth D (every pairing has a legal set within D)?
//   zcol read MAP GOOD.bits OUT             the authors' list of good columns -> my classes (one class number per line); the list is only a claim
//   zcol shares D OUT                       |R_D| of every class, and the total number of raw states within D (known from the logs of ../merge12)
//   zcol prove D LIST OUT [NODES] [SECONDS] for every class of LIST (highest share first when LIST has a second number): exact R_D, then the complete
//                                           search.  OUT: "class |R_D| good|bad|limit nodes seconds [pairing]", appended; classes already in OUT are
//                                           skipped, so a stopped run goes on.  Stops taking new classes after SECONDS.
//   zcol dump D LIST OUT                    for cross.cpp: class number, parity and the wing sets NOT within D (2^24 bits) of every class of LIST
#include "cols.h"
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  memoryCap(3.0);
  REQ(ac >= 4, "usage: see the head of zcol.cpp");
  const string mode = av[1];
  buildCols();
  printf("columns %u, classes %zu\n", NCOL, CC.size());
  if (mode == "read") {
    REQ(ac == 5, "zcol read MAP GOOD.bits OUT");
    int c[24];
    FILE* f = fopen(av[2], "r");
    REQ(f, "map");
    for (int& v : c) REQ(fscanf(f, "%d", &v) == 1, "map");
    fclose(f);
    vector<u8> b((size_t)1 << 22);
    f = fopen(av[3], "rb");
    REQ(f && fread(b.data(), 1, b.size(), f) == b.size() && fgetc(f) == EOF, "good-bits file must have 2^25 bits");
    fclose(f);
    auto mp = [&](u32 m) { u32 r = 0; for (int i = 0; i < 24; i++) if (m >> i & 1) r |= 1u << c[i]; return r; };
    vector<u32> in(CC.size(), 0);
    u64 raw = 0;
    // their index: (v16 << 8 | v8) << 1 | p, v16 over the up4 spots 0..15 (L R D U), v8 over 16..23 (B F)
    for (u32 i = 0; i < 1u << 25; i++) if (b[i >> 3] >> (i & 7) & 1) {
      const u32 v8 = i >> 1 & 255, v16 = i >> 9;
      REQ(__builtin_popcount(v8) == 4 && __builtin_popcount(v16) == 8, "a set bit is not a column");
      in[classOfCol[colOfMasks(mp(v16), mp(v8 << 16), i & 1)]]++, raw++;
    }
    FILE* o = fopen(av[4], "w");
    REQ(o, "cannot write");
    size_t n = 0;
    for (size_t k = 0; k < CC.size(); k++) { REQ(in[k] == 0 || (int)in[k] == CC[k].size, "the list cuts class %zu", k); if (in[k]) fprintf(o, "%zu\n", k), n++; }
    fclose(o);
    printf("list: %llu raw columns = %zu whole classes of mine\n", raw, n);
    return 0;
  }
  const int D = atoi(av[2]);
  buildBall5();
  printf("ball around the 48 goals, new states at 0..5: %llu %llu %llu %llu %llu %llu   %.1f s, %.2f GB\n", ballLayer[0], ballLayer[1], ballLayer[2], ballLayer[3], ballLayer[4], ballLayer[5], secs(), footprintBytes() / 1e9);
  vector<SetBits> R(nThreads(), SetBits(SBW));
  vector<Puller> P(nThreads());
  if (mode == "shares") {
    vector<u64> n(CC.size());
    parallel(CC.size(), 4, [&](size_t k, int t) { P[t].reach(CC[k].rep, D, R[t]); n[k] = sbCount(R[t]); });
    FILE* o = fopen(av[3], "w");
    REQ(o, "cannot write");
    u64 tot = 0;
    for (size_t k = 0; k < CC.size(); k++) fprintf(o, "%zu %llu %d\n", k, n[k], CC[k].size), tot += n[k] * CC[k].size;
    fclose(o);
    printf("words of at most %d moves: %llu; raw states within %d: %llu   %.1f s, peak %.2f GB\n", D - 5, P[0].words, D, tot, secs(), gPeak / 1e9);
    return 0;
  }
  if (mode == "dump") {
    REQ(ac == 5, "zcol dump D LIST OUT");
    FILE *f = fopen(av[3], "r"), *o = fopen(av[4], "wb");
    REQ(f && o, "files");
    char l[256];
    while (fgets(l, sizeof l, f)) {
      const u32 h[2] = {(u32)atoi(l), CC[atoi(l)].rep & 1};
      P[0].reach(CC[h[0]].rep, D, R[0]), toUnreached(R[0]);
      REQ(fwrite(h, 4, 2, o) == 2 && fwrite(R[0].data(), 8, SBW, o) == SBW, "cannot write");
    }
    fclose(o);
    return 0;
  }
  REQ(mode == "prove" && ac >= 5, "mode");
  const u64 limit = ac > 5 ? strtoull(av[5], 0, 10) : 0;
  const double stopAt = ac > 6 ? atof(av[6]) : 1e18;
  vector<std::pair<u64, int>> todo;
  std::set<int> have;
  if (FILE* f = fopen(av[4], "r")) { char l[1024]; while (fgets(l, sizeof l, f)) { int k; char w[16]; if (sscanf(l, "%d %*u %15s", &k, w) == 2 && strchr(l, '\n')) have.insert(k); } fclose(f); }
  {
    FILE* f = fopen(av[3], "r");
    REQ(f, "list");
    char l[256];
    while (fgets(l, sizeof l, f)) { int k; u64 s = 0; REQ(sscanf(l, "%d %llu", &k, &s) >= 1 && k >= 0 && k < (int)CC.size(), "list line"); if (!have.count(k)) todo.push_back({s, k}); }
    fclose(f);
  }
  std::stable_sort(todo.begin(), todo.end(), [](auto& a, auto& b) { return a.first > b.first; });
  printf("%zu classes done before, %zu to do, depth %d, %d threads\n", have.size(), todo.size(), D, nThreads());
  FILE* o = fopen(av[4], "a");
  REQ(o, "cannot write");
  setvbuf(o, nullptr, _IOLBF, 0);
  std::mutex mu;
  long cnt[3] = {0, 0, 0}, nd = 0, skipped = 0;
  u64 nodes = 0;
  double work = 0, next = 60;
  vector<std::unique_ptr<PairSearch>> ps;
  for (int t = 0; t < nThreads(); t++) ps.emplace_back(new PairSearch);
  parallel(todo.size(), 1, [&](size_t i, int t) {
    if (secs() > stopAt) { std::lock_guard<std::mutex> g(mu); skipped++; return; }
    const int k = todo[i].second;
    const double a = secs();
    P[t].reach(CC[k].rep, D, R[t]);
    const u64 n = toUnreached(R[t]);
    const bool ok = ps[t]->run(R[t].data(), CC[k].rep & 1, limit);
    const int r = ok ? 0 : ps[t]->found ? 1 : 2;
    u64 nn = 0;
    for (u64 v : ps[t]->nodes) nn += v;
    const double dt = secs() - a;
    std::lock_guard<std::mutex> g(mu);
    string line = std::to_string(k) + " " + std::to_string(n) + (r == 0 ? " good " : r == 1 ? " bad " : " limit ") + std::to_string(nn);
    char b[32];
    snprintf(b, sizeof b, " %.2f", dt);
    line += b;
    if (r == 1) for (int j = 0; j < 12; j++) snprintf(b, sizeof b, " %d-%d", ps[t]->X[j], ps[t]->Y[j]), line += b;
    fprintf(o, "%s\n", line.c_str());
    cnt[r]++, nd++, nodes += nn, work += dt;
    if (secs() > next) next = secs() + 60, printf("  %ld of %zu: good %ld, bad %ld, limit %ld; share now %.3f%%; %.2f thread-s per class; %.0f s\n", nd, todo.size(), cnt[0], cnt[1], cnt[2], n / 27041.56, work / nd, secs());
  });
  fclose(o);
  printf("PROVE depth %d: %ld classes in this run: good %ld, bad %ld, limit %ld, not started %ld; %.3e nodes, %.0f thread-s; %.1f s, peak %.2f GB\n", D, nd, cnt[0], cnt[1], cnt[2], skipped, (double)nodes, work, secs(), gPeak / 1e9);
}
