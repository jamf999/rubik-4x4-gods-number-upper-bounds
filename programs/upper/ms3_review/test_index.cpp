// test_index.cpp -- exhaustive check of the index and random checks of the kernel against the slow definition
#include "index.h"
#include <atomic>
#include <random>
#include <thread>
using namespace std;
int main() {
  buildIndex();
  Model M(0);
  // 1. every address decodes to an even matching, and encodes back to itself: the index is a bijection onto the even matchings
  atomic<int> nx(0);
  vector<thread> th;
  for (int t = 0; t < 8; t++)
    th.emplace_back([&] {
      Ker K;
      K.tab = (u8*)aligned_alloc(16384, 16384 * 14);
      buildKer(K, IDT, 0, 0);
      vector<u16> in(NIN);
      vector<u64> key(NIN);
      for (int i = 0; i < NIN; i++) in[i] = i;
      for (int P; (P = nx++) < NP;) {
        keysOf(K, P, in.data(), NIN, key.data());
        for (int i = 0; i < NIN; i++) {
          P12 v;
          int used = 0;
          for (int j = 0; j < 12; j++) used |= 1 << (v[j] = key[i] >> (4 * j) & 15);
          int par = 0;
          for (int a = 0; a < 12; a++)
            for (int b = 0; b < a; b++) par ^= v[b] > v[a];
          CHECK(used == 4095 && !par, "address does not decode to an even permutation");
          CHECK(addrOfKey(key[i]) == (u32)P * NIN + i, "address does not come back");
        }
      }
    });
  for (auto& t : th) t.join();
  printf("index: all %llu addresses decode to even matchings and encode back\n", (unsigned long long)NP * NIN);
  // 2. random transforms (moves, symmetries and products), both systems
  mt19937_64 rng(1);
  Ker K;
  K.tab = (u8*)aligned_alloc(16384, 16384 * 14);
  size_t n = 0;
  for (int it = 0; it < 600; it++) {
    Tr T = IDT;
    for (int j = rng() % 5; j >= 0; j--) T = composeT(rng() % 2 ? M.moves[rng() % M.moves.size()].t : M.sym[rng() % 64].t, T);
    if (it % 3 == 0) {  // arbitrary permutations of equal parity
      for (auto* p : {&T.A, &T.B}) {
        for (int i = 11; i > 0; i--) swap((*p)[i], (*p)[rng() % (i + 1)]);
        if (parityOf(*p)) swap((*p)[0], (*p)[1]);
      }
      T.inv = rng() & 1;
    }
    int from = rng() % NSYS, to = rng() % NSYS;
    buildKer(K, T, from, to);
    for (int r = 0; r < 200; r++) {
      int P = rng() % NP;
      u16 in[8];
      u64 key[8];
      for (auto& x : in) x = rng() % NIN;
      keysOf(K, P, in, 8, key);
      for (int i = 0; i < 8; i++) {
        P12 pi = unrank((u32)P * NIN + in[i], from);
        CHECK(slowRank(pi, from) == (u32)P * NIN + in[i], "unrank / slowRank");
        CHECK(slowRank(applyT(T, pi), to) == addrOfKey(key[i]), "kernel differs from the definition");
        CHECK(applyT(invertT(T), applyT(T, pi)) == pi, "inverse transform");
        n++;
      }
    }
  }
  printf("kernel: %zu images equal the slow definition\n", n);
}
