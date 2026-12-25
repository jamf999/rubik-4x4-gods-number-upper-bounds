// canon_list.cpp -- rewrites a list of stage-1' slot numbers (u64, s1p_metric's index; any slot, canonical or not) as the
// canonical class numbers of s1p_metric's canonIdx, sorted and without repeats.  Used to compare class lists made by other
// programs (e.g. a converter from another numbering) with scan2's lists, which are canonical.
// Includes s1p_metric.cpp (main renamed), like decode_list.cpp; light (no table is loaded).
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/pilot_bin/canon_list" canon_list.cpp
//   "$TMPDIR/pilot_bin/canon_list" SSTM|BTM <in.bin> <out.bin>
#define main s1p_main
#include "s1p_metric.cpp"
#undef main

int main(int ac, char** av) {
  CHECK(ac == 4, "usage: canon_list SSTM|BTM in.bin out.bin");
  setvbuf(stdout, 0, _IOLBF, 0);
  setup(av[1], "p12");
  FILE* f = fopen(av[2], "rb");
  CHECK(f, "cannot open %s", av[2]);
  fseek(f, 0, SEEK_END);
  vector<u64> U(ftell(f) / 8);
  fseek(f, 0, SEEK_SET);
  CHECK(fread(U.data(), 8, U.size(), f) == U.size(), "read");
  fclose(f);
  const u64 NSLOT = (u64)NROWS * PERROW;
  vector<u64> C;
  size_t already = 0;
  for (u64 gi : U) {
    CHECK(gi < NSLOT, "slot %llu out of range", (unsigned long long)gi);
    u32 a, a1, b;
    int p;
    decode(gi, a, a1, b, p);
    u64 c = canonIdx(a, a1, b, p);
    CHECK(c / PERROW == gi / PERROW, "row changed");  // the row (pair A's orbit) is part of the class
    CHECK(isCanon(c), "canonIdx gave a non-canonical slot");
    if (c == gi) already++;
    C.push_back(c);
  }
  sort(C.begin(), C.end());
  size_t n0 = C.size();
  C.erase(unique(C.begin(), C.end()), C.end());
  u64 raw = 0;
  for (u64 c : C) raw += weightOf(c);
  FILE* o = fopen(av[3], "wb");
  CHECK(o, "cannot write %s", av[3]);
  CHECK(fwrite(C.data(), 8, C.size(), o) == C.size(), "write");
  fclose(o);
  printf("canon_list: %zu slots read, %zu already canonical, %zu different classes (%zu repeats), raw %llu; written to %s\n",
         U.size(), already, C.size(), n0 - C.size(), (unsigned long long)raw, av[3]);
  return 0;
}
