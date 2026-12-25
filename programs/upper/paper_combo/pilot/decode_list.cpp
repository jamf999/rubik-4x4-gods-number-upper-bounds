// decode_list.cpp -- writes stage-1' classes of a list (sorted u64 class indices of s1p_metric's index) as centre masks of up4.h, for
// programs that do not include the stage-1' index (../../obtm54_review/cert.cpp).  The index does not depend on the metric, so the OBTM list
// layer_12.bin can be read with "SSTM" or "BTM".  Includes s1p_metric.cpp (main renamed).
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/pilot_bin/decode_list" decode_list.cpp
//   "$TMPDIR/pilot_bin/decode_list" SSTM|BTM <list.bin> <out.txt> [n seed]      (n > 0: a random sample of n classes, else all)
// Output lines:  CLS <index> <a> <a1> <b> <par> <weight>     (masks in hex; weight = raw states of the class)
#define main s1p_main
#include "s1p_metric.cpp"
#undef main

int main(int ac, char** av) {
  CHECK(ac >= 4, "usage: decode_list SSTM|BTM list.bin out.txt [n seed]");
  setvbuf(stdout, 0, _IOLBF, 0);
  setup(av[1], "p12");
  FILE* f = fopen(av[2], "rb");
  CHECK(f, "cannot open %s", av[2]);
  fseek(f, 0, SEEK_END);
  vector<u64> U(ftell(f) / 8);
  fseek(f, 0, SEEK_SET);
  CHECK(fread(U.data(), 8, U.size(), f) == U.size(), "read");
  fclose(f);
  long n = ac > 4 ? atol(av[4]) : 0;
  u64 seed = ac > 5 ? strtoull(av[5], 0, 10) : 1;
  vector<u64> pick;
  if (n > 0 && n < (long)U.size()) {
    mt19937_64 rng(seed);
    set<size_t> s;
    while ((long)s.size() < n) s.insert(rng() % U.size());
    for (size_t i : s) pick.push_back(U[i]);
  } else
    pick = U;
  FILE* o = fopen(av[3], "w");
  CHECK(o, "cannot write %s", av[3]);
  for (u64 gi : pick) {
    u32 a, a1, b;
    int p;
    decode(gi, a, a1, b, p);
    CHECK(isCanon(gi), "class %llu is not canonical", (unsigned long long)gi);
    fprintf(o, "CLS %llu %06x %06x %06x %d %u\n", (unsigned long long)gi, a, a1, b, p, weightOf(gi));
  }
  fclose(o);
  printf("decode_list: %zu of %zu classes written to %s\n", pick.size(), U.size(), av[3]);
  return 0;
}
