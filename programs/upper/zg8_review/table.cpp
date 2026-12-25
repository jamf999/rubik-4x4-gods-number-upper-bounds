// table.cpp -- stage 1' distance layers recomputed (definitions: stage1.h).
//   V(0) = goals,  V(t+1) = V(t) + all states with a neighbour in V(t) under one of the 63 block turns; two full bit tables, never updated in place.
//   table GOODLIST OUTDIR [RANDOM [DEEP]]
//      GOODLIST  either the result file of prove.cpp (lines "class, author's number, 0 ..." = proved) or "author:CLASSFILE:MAP" (classes marked covered)
//      OUTDIR    samples.txt: RANDOM random raw states and DEEP states of the last layer with their distances (for ida.cpp)
//   ZR_SAVE=t writes V(t) to OUTDIR/within_t.bin (902 MB).
#include "stage1.h"
#include <sys/statvfs.h>
using namespace zr;

struct Fix {  // slots of a row that a symmetry of its representative keeps
  vector<u16> bc;
  u64 sp;
};
int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  REQ(ac >= 3, "usage: see the head of table.cpp");
  capMemory(2.6);
  buildGeometry();
  buildColumns();
  buildStage1();
  vector<int> good;
  if (!strncmp(av[1], "author:", 7)) {
    string s = av[1] + 7;
    const size_t c = s.rfind(':');
    Up4Map M(s.substr(c + 1).c_str());
    for (auto& a : readAuthorClasses(s.substr(0, c).c_str(), M))
      if (a.st == 'c') good.push_back(klassOf[a.q]);
  } else {
    FILE* f = fopen(av[1], "r");
    REQ(f, "cannot read %s", av[1]);
    char line[600];
    int k, h, r;
    while (fgets(line, sizeof line, f))
      if (strchr(line, '\n') && sscanf(line, "%d %d %d", &k, &h, &r) == 3 && r == 0) good.push_back(k);
    fclose(f);
  }
  std::sort(good.begin(), good.end());
  REQ(std::unique(good.begin(), good.end()) == good.end(), "a class twice");
  setGood(good);
  u64 gc = 0;
  for (u8 g : goodCol) gc += g;
  const size_t R = rowRep.size();
  printf("%zu good classes, %llu raw columns of %d; %zu rows  (%.1f s)\n", good.size(), gc, NQ, R, secs());

  // symmetries of the representatives: for counting classes (orbits of the 48 symmetries and the two exchanges) with Burnside's lemma
  vector<vector<Fix>> fixes(R);
  u64 classesAll = 0, slotsAll = (u64)R * NBC * NSP * 2;
  parFor(R, 64, [&](size_t r, int) {
    const u32 a = rowRep[r], rest = FULL ^ a;
    for (int g = 0; g < 48; g++) {
      if (SYC[g](a) != a || g == 0) continue;
      Fix f;
      f.sp = 0;
      for (int i = 0; i < NSP; i++) {
        const u32 w = spreadBits(spMask[i], a), v = SYC[g](w);
        if (v == w || v == (a ^ w)) f.sp |= 1ull << i;
      }
      for (int i = 0; i < NBC && f.sp; i++) {
        const u32 w = spreadBits(bcMask[i], rest), v = SYC[g](w);
        if (v == w || v == (rest ^ w)) f.bc.push_back(i);
      }
      fixes[r].push_back(f);
    }
    REQ((int)(fixes[r].size() + 1) * rowSize[r] == 48, "orbit and stabiliser");
  });
  {
    REQ(SYC[0](0x123456) == 0x123456, "symmetry 0 is not the identity");
    for (size_t r = 0; r < R; r++) {
      u64 n = (u64)NBC * NSP * 2;
      for (auto& f : fixes[r]) n += 2 * f.bc.size() * __builtin_popcountll(f.sp);
      REQ(n % (fixes[r].size() + 1) == 0, "Burnside");
      classesAll += n / (fixes[r].size() + 1);
    }
    printf("%llu slots, %llu classes, 1325171647800 raw states  (%.1f s)\n", slotsAll, classesAll, secs());
  }

  Table V, N;
  V.init(), N.init();
  // samples: random raw states, uniform
  std::mt19937_64 rng(20261224);
  struct Smp {
    Raw1 s;
    int d;
  };
  vector<Smp> smp;
  const size_t nRandom = ac > 3 ? atol(av[3]) : 20000, nDeep = ac > 4 ? atol(av[4]) : 2000;
  auto randomSub = [&](u32 set, int k) {
    vector<int> v;
    for (u32 s = set; s; s &= s - 1) v.push_back(__builtin_ctz(s));
    std::shuffle(v.begin(), v.end(), rng);
    u32 r = 0;
    for (int i = 0; i < k; i++) r |= 1u << v[i];
    return r;
  };
  for (size_t i = 0; i < nRandom; i++) {
    Raw1 s;
    s.a = randomSub(FULL, 8), s.a1 = randomSub(s.a, 4), s.b = randomSub(FULL ^ s.a, 8), s.p = rng() & 1;
    smp.push_back({s, -1});
  }

  // goals
  std::atomic<u64> goalSlots(0);
  parFor(R, 16, [&](size_t r, int) {
    if (rowRep[r] != XS && rowRep[r] != YS && rowRep[r] != ZS) return;
    for (int bc = 0; bc < NBC; bc++) {
      u64 p[2] = {0, 0};
      for (int e = 0; e < 2; e++)
        for (int sp = 0; sp < NSP; sp++) {
          const Raw1 s = rawOf({(u32)r, bc, sp, e});
          if (isGoal(s)) p[e] |= 1ull << sp;
        }
      V.set(r, bc, p[0], p[1]);
      goalSlots += __builtin_popcountll(p[0]) + __builtin_popcountll(p[1]);
    }
  });
  printf("%llu goal slots  (%.1f s, %.2f GB)\n", goalSlots.load(), secs(), footprintBytes() / 1e9);

  struct Deep {
    Slot s;
    u64 key;
  };
  u64 sumRaw = 0, sumClasses = 0;
  vector<u8> fullRow(R, 0);
  printf("%3s %14s %20s\n", "d", "classes", "raw states");
  for (int d = 0;; d++) {
    // V = states within d; N = states within d - 1 (d > 0).  Count what is new, check samples.
    std::atomic<u64> raw(0), cls(0), left(0);
    vector<vector<Deep>> deep(nThreads());
    parFor(R, 16, [&](size_t r, int t) {
      u64 n = 0, miss = 0, fx = 0;
      vector<u64> nw(NBC * 2);
      for (int bc = 0; bc < NBC; bc++) {
        u64 a, b, c = 0, e = 0;
        V.get(r, bc, a, b);
        if (d) N.get(r, bc, c, e);
        REQ(!(c & ~a) && !(e & ~b), "a layer lost a state");
        nw[2 * bc] = a & ~c, nw[2 * bc + 1] = b & ~e;
        n += __builtin_popcountll(nw[2 * bc]) + __builtin_popcountll(nw[2 * bc + 1]);
        miss += 70 - __builtin_popcountll(a) - __builtin_popcountll(b);
      }
      fx = n;
      for (auto& f : fixes[r])
        for (u16 bc : f.bc) fx += __builtin_popcountll(nw[2 * bc] & f.sp) + __builtin_popcountll(nw[2 * bc + 1] & f.sp);
      REQ(fx % (fixes[r].size() + 1) == 0, "the layer is not closed under the symmetries of row %zu", r);
      raw += n * 4 * rowSize[r], cls += fx / (fixes[r].size() + 1), left += miss;
      fullRow[r] = miss == 0;
      if (d >= 6 && n) {  // some states of this layer, kept only if it is the last one: smallest hash values
        for (int j = 0; j < 2 * NBC; j++)
          for (u64 w = nw[j]; w; w &= w - 1) {
            const int sp = __builtin_ctzll(w);
            u64 h = ((u64)r * NBC + j / 2) * 70 + sp * 2 + (j & 1);
            h = (h ^ h >> 31) * 0x9e3779b97f4a7c15ull, h = (h ^ h >> 29) * 0xbf58476d1ce4e5b9ull, h ^= h >> 32;
            if (h < ~0ull / 4000) deep[t].push_back({{(u32)r, j / 2, sp, j & 1}, h});
          }
      }
    });
    printf("%3d %14llu %20llu   (%.0f s, %.2f GB)\n", d, cls.load(), raw.load(), secs(), footprintBytes() / 1e9);
    sumRaw += raw, sumClasses += cls;
    for (auto& s : smp)
      if (s.d < 0 && V.has(slotOf(s.s))) s.d = d;
    if (const char* e = getenv("ZR_SAVE"))
      if (atoi(e) == d) {
        struct statvfs f;
        REQ(!statvfs(av[2], &f) && (double)f.f_bavail * f.f_frsize > 9e9, "less than 9 GB free: nothing written");
        const string fn = string(av[2]) + "/within_" + std::to_string(d) + ".bin";
        FILE* o = fopen(fn.c_str(), "wb");
        REQ(o && fwrite(V.b.data(), 1, V.b.size(), o) == V.b.size() && !fclose(o), "writing %s", fn.c_str());
        printf("    written: %s\n", fn.c_str());
      }
    if (!left || !raw) {
      REQ(raw, "layer %d is empty and %llu slots are not reached", d, left.load());
      REQ(sumRaw == 1325171647800ull && sumClasses == classesAll, "sums");
      printf("every state is reached: largest distance %d; the sums are the totals\n", d);
      vector<Deep> all;
      for (auto& v : deep) all.insert(all.end(), v.begin(), v.end());
      std::sort(all.begin(), all.end(), [](const Deep& a, const Deep& b) { return a.key < b.key; });
      if (all.size() > nDeep) all.resize(nDeep);
      for (auto& x : all) {  // a random raw state of the slot: random symmetry and names
        Raw1 s = rawOf(x.s);
        const int g = rng() % 48;
        s.a = SYC[g](s.a), s.a1 = SYC[g](s.a1), s.b = SYC[g](s.b);
        if (rng() & 1) s.a1 ^= s.a;
        if (rng() & 1) s.b = FULL ^ s.a ^ s.b;
        smp.push_back({s, d});
      }
      break;
    }
    // next: N = V + neighbours.  Pull: a state of (row, bc) looks at its 63 neighbours in V.
    parFor(R, 4, [&](size_t r, int) {
      if (fullRow[r]) {
        memcpy(&N.b[Table::at(r, 0)], &V.b[Table::at(r, 0)], NBC * 9);
        return;
      }
      const u32 a = rowRep[r];
      static thread_local u64 n0[NBC], n1[NBC], T[5][256];
      static thread_local u32 lo[256], hi[256];
      for (int bc = 0; bc < NBC; bc++) V.get(r, bc, n0[bc], n1[bc]);
      for (int m = 0; m < 63; m++) {
        const u32 q = rank8(MVC[m](a)), row2 = rowOf[q], rep2 = rowRep[row2];
        const P24 pi = then(MV[m].c, SYMS[rowSym[q]].c);
        // positions
        int posA[24], posR[24];
        for (int i = 0, x = 0, y = 0; i < 24; i++)
          if (rep2 >> i & 1) posA[i] = x++, posR[i] = -1;
          else posR[i] = y++, posA[i] = -1;
        u32 e8[8], e16[16];
        int x = 0, y = 0;
        for (int i = 0; i < 24; i++)
          if (a >> i & 1) REQ(posA[pi[i]] >= 0, "pair A"), e8[x++] = 1u << posA[pi[i]];
          else REQ(posR[pi[i]] >= 0, "pairs B, C"), e16[y++] = 1u << posR[pi[i]];
        lo[0] = hi[0] = 0;
        for (int v = 1; v < 256; v++) {
          const int b = __builtin_ctz(v);
          lo[v] = lo[v & (v - 1)] | e16[b], hi[v] = hi[v & (v - 1)] | e16[8 + b];
        }
        u64 outBit[40] = {};
        for (int s = 0; s < NSP; s++) {  // split s of a -> split s2 of the neighbour's representative
          u32 w = 0;
          for (int i = 0; i < 8; i++)
            if (spMask[s] >> i & 1) w |= e8[i];
          if (!(w & 1)) w ^= 0xff;
          const int s2 = spRank[w >> 1];
          REQ(s2 < NSP && !outBit[s2], "split map");
          outBit[s2] = 1ull << s;
        }
        for (int b = 0; b < 5; b++) {
          T[b][0] = 0;
          for (int v = 1; v < 256; v++) T[b][v] = T[b][v & (v - 1)] | outBit[8 * b + __builtin_ctz(v)];
        }
        const bool odd = MV[m].odd;
        for (int bc = 0; bc < NBC; bc++) {
          const u32 v = bcMask[bc];
          u32 w = lo[v & 255] | hi[v >> 8];
          w ^= (w & 1) - 1 & 0xffff;
          u64 a0, a1;
          V.get(row2, bcRank[w >> 1], a0, a1);
          if (odd) std::swap(a0, a1);
          n0[bc] |= T[0][a0 & 255] | T[1][a0 >> 8 & 255] | T[2][a0 >> 16 & 255] | T[3][a0 >> 24 & 255] | T[4][a0 >> 32];
          n1[bc] |= T[0][a1 & 255] | T[1][a1 >> 8 & 255] | T[2][a1 >> 16 & 255] | T[3][a1 >> 24 & 255] | T[4][a1 >> 32];
        }
      }
      for (int bc = 0; bc < NBC; bc++) N.set(r, bc, n0[bc], n1[bc]);
    });
    std::swap(V, N);
  }
  const string fn = string(av[2]) + "/samples.txt";
  FILE* o = fopen(fn.c_str(), "w");
  REQ(o, "cannot write %s", fn.c_str());
  int hist[16] = {};
  for (size_t i = 0; i < smp.size(); i++) {
    REQ(smp[i].d >= 0, "sample without a distance");
    if (i < nRandom) hist[smp[i].d]++;
    fprintf(o, "%06x %06x %06x %d %d\n", smp[i].s.a, smp[i].s.a1, smp[i].s.b, smp[i].s.p, smp[i].d);
  }
  fclose(o);
  printf("%zu random states by distance:", nRandom);
  for (int i = 0; i < 16; i++)
    if (hist[i]) printf("  %d: %d", i, hist[i]);
  printf("\nTABLE DONE (%.0f s, peak %.2f GB)\n", secs(), peakBytes / 1e9);
}
