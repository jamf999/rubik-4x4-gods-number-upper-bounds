// cert_t.cpp -- the certificate checker of the second programs of ../../sstm52_review/ (written to recheck an earlier bound, SSTM <= 52, with
// stages 1+2 <= 17), with the bound T for stages 1+2 as a parameter: environment R52_T (default 17).  It reads only the class list and the
// words of the first program ("the author") and has its own moves, families and pairing search.
// Use for SSTM <= 51 (T = 16): the words of rowcert_t's certificates (d = 10: budget 6, d = 11: budget 5) are applied again and every class
// is decided by the complete pairing search.  At T = 16 there is no second list of uncovered classes to compare with, so pass an empty
// file as MY_UNCOVERED.txt; the first output line then says DIFFERENT, which means nothing here.
//   clang++ -O3 -std=c++17 -mcpu=native -Wall -Wno-unused-function -o "$TMPDIR/pilot_bin/cert_t" cert_t.cpp
//   R52_T=16 R52_THREADS=6 nice -n 10 "$TMPDIR/pilot_bin/cert_t" MAP AUTHOR_LIST.bin AUTHOR_CERTS.txt /dev/null [OUT]
//   (MAP is written by ../../sstm52_review/geocheck.cpp: ./geocheck MAP)
//
// Certificate for a class x = (a, a1, b, p): words w of unit moves.  After w the centres of x are at a merged stage 3 start (pair P on an axis with one of
// the 12 patterns, other pairs on the other axes, even parity); if the wing set w(S) then lies within T-|w| moves of a full start (the family of
// that column), S is a labelling that finishes stages 1+2 within T.  R = all such S over the words.  x is certified iff every
// pairing has a legal set (at x's parity) in R -- decided by the complete search of pairing.h.  Nothing in this depends on how b and c are coloured inside.
// OUT: per class  a a1 b p  |R|  and nothing else (masks in my numbering).
#include "../../sstm52_review/family.h"
#include "../../sstm52_review/s1.h"
static vector<int> cm(24);
static u32 mapSet(u32 s) { u32 r = 0; for (; s; s &= s - 1) r |= 1u << cm[__builtin_ctz(s)]; return r; }
struct Key { int row, col, p, s; bool operator<(const Key& o) const { return std::tie(row, col, p, s) < std::tie(o.row, o.col, o.p, o.s); } bool operator==(const Key& o) const { return row == o.row && col == o.col && p == o.p && s == o.s; } };
static Key classKey(u32 a, u32 a1, u32 b, int p) {  // least slot over all 48 symmetries (exchange of b, c and of P's colours is built into the slot)
  Key best{1 << 30, 0, 0, 0};
  const int r = rowOf[(*RA)(a)];
  const u32 A = repA[r];
  for (int g = 0; g < 48; g++) if (GC[g](a) == A) { Key k{r, COL[squeeze(GC[g](b), ALL24 ^ A)], p, SPL[squeeze(GC[g](a1), A)]}; if (k < best) best = k; }
  return best;
}
static int R52T = 17;
int main(int ac, char** av) {
  if (const char* e = getenv("R52_T")) R52T = atoi(e);
  guardMemory(1.5);
  NEED(ac >= 5, "usage");
  buildCube(), buildColumns(), buildS1();
  FILE* f = fopen(av[1], "r");
  NEED(f, "map");
  int wm[24], sm[48];
  for (int& v : cm) NEED(fscanf(f, "%d", &v) == 1, "map");
  for (int& v : wm) NEED(fscanf(f, "%d", &v) == 1, "map");
  for (int& v : sm) NEED(fscanf(f, "%d", &v) == 1, "map");
  fclose(f);
  // author's row order: classes of 8-sets under the 48 symmetries, representative = least mask IN THE AUTHOR'S numbering, rows by increasing representative
  vector<u32> theirRep;
  {
    int back[24];
    for (int i = 0; i < 24; i++) back[cm[i]] = i;
    vector<u8> seen(RA->set.size(), 0);
    for (u32 m : RA->set) {
      if (seen[(*RA)(m)]) continue;
      theirRep.push_back(m);
      const u32 mine = mapSet(m);
      for (int g = 0; g < 48; g++) { u32 t = GC[g](mine), r = 0; for (int i = 0; i < 24; i++) if (t >> i & 1) r |= 1u << back[i]; seen[(*RA)(r)] = 1; }
    }
    NEED((int)theirRep.size() == NR, "row count");
  }
  vector<u32> s3, s7;
  for (u32 v = 0; v < 128; v++) if (__builtin_popcount(v) == 3) s3.push_back(v);
  for (u32 v = 0; v < 32768; v++) if (__builtin_popcount(v) == 7) s7.push_back(v);
  NEED(s3.size() == 35 && s7.size() == 6435, "subsets");
  struct Cls { u64 id; u32 a, a1, b; int p; Key k; vector<vector<int>> words; int state = -1; u64 size = 0, nodes = 0; };
  auto decode = [&](u64 gi) {
    Cls c;
    c.id = gi;
    const u64 row = gi / 450450, r = gi % 450450, key = r >> 1;
    NEED(row < theirRep.size(), "class index");
    const u32 a = theirRep[row];
    c.p = r & 1;
    c.a = mapSet(a), c.a1 = mapSet(spread(1 | s3[key / 6435] << 1, a)), c.b = mapSet(spread(1 | s7[key % 6435] << 1, ALL24 ^ a));
    c.k = classKey(c.a, c.a1, c.b, c.p);
    return c;
  };
  std::set<Key> theirs, mine, certified;
  f = fopen(av[2], "rb");
  NEED(f, "author list");
  u64 g;
  while (fread(&g, 8, 1, f) == 1) theirs.insert(decode(g).k);
  fclose(f);
  f = fopen(av[4], "r");
  NEED(f, "my list");
  { u32 a, a1, b; int p; while (fscanf(f, "%u %u %u %d", &a, &a1, &b, &p) == 4) mine.insert(classKey(a, a1, b, p)); }
  fclose(f);
  size_t common = 0;
  for (auto& k : theirs) common += mine.count(k);
  printf("uncovered classes: author %zu, mine %zu, common %zu -> %s\n", theirs.size(), mine.size(), common, common == mine.size() && common == theirs.size() ? "IDENTICAL SETS" : "DIFFERENT");
  // certificates
  vector<Cls> C;
  f = fopen(av[3], "r");
  NEED(f, "certificates");
  char line[4096];
  while (fgets(line, sizeof line, f)) {
    if (!strncmp(line, "  word", 6)) {
      vector<int> w;
      for (char* q = strtok(line + 6, " \n"); q; q = strtok(0, " \n")) {
        const int m = atoi(q), blk = m / 3 % 7;
        NEED(m >= 0 && m < 63 && blk % 2 == 0, "move %d is not a single layer", m);
        w.push_back(unitIndex(m / 21, blk / 2, m % 3 + 1));
      }
      NEED(!C.empty() && w.size() >= 1 && w.size() <= 14, "word");
      C.back().words.push_back(w);
    } else C.push_back(decode(strtoull(line, 0, 10)));
  }
  fclose(f);
  buildBall3();
  buildWords36(3);
  const Bits all = allTwelve();
  std::mutex mu;
  std::map<std::pair<u64, int>, std::shared_ptr<Bits>> famCache;
  auto fam = [&](const Cfg& c, int n) {
    std::lock_guard<std::mutex> l(mu);
    auto& p = famCache[{cfgKey(c), n}];
    if (!p) { p = std::make_shared<Bits>(BW, 0); reachFamily(c, n, *p); }
    return p;
  };
  std::atomic<long> nWords(0), lens[15];
  for (auto& l : lens) l = 0;
  inParallel(C.size(), 1, [&](size_t i, int) {
    Cls& x = C[i];
    Bits R(BW, 0);
    for (auto& w : x.words) {
      Cfg c{x.a, x.a1, x.b, (u8)x.p};
      Pm wing;
      for (int j = 0; j < 24; j++) wing[j] = j;
      for (int u : w) { c = moved(c, UC[u], TU[u].wodd); for (int j = 0; j < 24; j++) wing[j] = TU[u].w[wing[j]]; }
      const int X = axisOfMask(c.a);
      NEED(X >= 0 && axisOfMask(c.b) >= 0 && c.p == 0 && contains(PATX[X], c.a1), "class %llu: a word does not end at a stage 3 centre pattern with even parity", x.id);
      const int left = R52T - (int)w.size();
      NEED(left >= 3 && left <= 6, "word length %zu", w.size());
      auto F = fam(c, left);
      const Im back(inverseOf(wing).data());
      for (size_t j = 0; j < BW; j++) for (u64 v = (*F)[j]; v; v &= v - 1) put(R, back((u32)(j << 6 | __builtin_ctzll(v))));
      nWords++, lens[w.size()]++;
    }
    for (size_t j = 0; j < BW; j++) { NEED(!(R[j] & ~all[j]), "not a 12-set"); x.size += __builtin_popcountll(R[j]); R[j] ^= all[j]; }
    PairSearch ps;
    x.state = ps.run(R, all, x.p);
    x.nodes = ps.allNodes();
  });
  int ok = 0, odd = 0;
  u64 worst = 1e9;
  for (auto& x : C) { if (x.state == 0) ok++, certified.insert(x.k); odd += x.p; worst = std::min(worst, x.size); }
  printf("certificates: %zu classes (%d with odd parity), %ld words (", C.size(), odd, nWords.load());
  for (int l = 0; l < 15; l++) if (lens[l]) printf(" %ld of length %d", lens[l].load(), l);
  printf(" ); smallest R: %llu wing sets\n", worst);
  printf("certified by my own search: %d of %zu\n", ok, C.size());
  size_t left = 0;
  for (auto& k : mine) left += !certified.count(k);
  printf("of my uncovered classes, not certified: %zu\n", left);
  if (ac > 5) { FILE* o = fopen(av[5], "w"); for (auto& x : C) { fprintf(o, "C %u %u %u %d %llu %zu\n", x.a, x.a1, x.b, x.p, x.size, x.words.size()); for (auto& w : x.words) { fprintf(o, "W"); for (int u : w) fprintf(o, " %d", u); fprintf(o, "\n"); } } fclose(o); }
  printf("CERT %s  (T = %d)  %.1f s, peak %.2f GB\n", ok == (int)C.size() && left == 0 ? "ALL HOLD" : "NOT COMPLETE", R52T, now(), peakFoot / 1e9);
}
