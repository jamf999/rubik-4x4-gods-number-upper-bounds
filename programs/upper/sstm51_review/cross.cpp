// cross.cpp -- the wing sets of my program (zcol dump), decided by the search of the SSTM 52 review (../sstm52_review/pairing.h, unchanged): a second,
// separately written implementation.   cross DUMP
#include "../sstm52_review/pairing.h"
#include <atomic>
#include <mutex>
#include <thread>
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  NEED(ac == 2, "cross DUMP");
  buildCube();
  // my names: place k and place k+12 are the wings of one edge.  Its sign function uses its own names; both differ by a constant sign.
  u8 s[12], t[12];
  for (int k = 0; k < 12; k++) s[k] = k, t[k] = k + 12;
  const int shift = signOfLabelling(s, t);
  struct Job { u32 cls, p; Bits U; int r; u64 nodes; };
  vector<Job> v;
  FILE* f = fopen(av[1], "rb");
  NEED(f, "DUMP");
  u32 h[2];
  while (fread(h, 4, 2, f) == 2) { v.push_back({h[0], h[1], Bits(BW), -1, 0}); NEED(fread(v.back().U.data(), 8, BW, f) == BW, "short file"); }
  fclose(f);
  const Bits all = allTwelve();
  std::atomic<size_t> at(0);
  vector<std::thread> th;
  for (int k = 0; k < 4; k++) th.emplace_back([&] { PairSearch ps; for (size_t i; (i = at++) < v.size();) v[i].r = ps.run(v[i].U, all, v[i].p ^ shift), v[i].nodes = ps.allNodes(); });
  for (auto& x : th) x.join();
  for (auto& j : v) printf("%u %s %llu\n", j.cls, j.r == 0 ? "good" : j.r == 1 ? "bad" : "limit", (unsigned long long)j.nodes);
}
