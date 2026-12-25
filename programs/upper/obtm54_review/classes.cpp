// classes.cpp -- the classes at stage 1' distance 12: comparison with the author's list, and the route switch.
//
//   classes compare LAYER12 UNCOVERED
//     LAYER12    author's layer_12.bin (64-bit class numbers), UNCOVERED  author's uncovered.txt
//   Reads rows.bin and deepest.txt (written by s1p) from RV_DATA; writes uncovered_own.txt there.
//
// Route switch: any of the three pairs may play the special pair (rename the colours by a rotation).  With pair P special there are two ways
// to at most 18: T1(P) <= 7 (stage 1, then the 43-move stage 2: 7 + 11), or stage 1' distance of P at most 11 (11 + 7).  The class
// (a, a1, b, p) fixes the split of the pair a only, so for another pair ALL 35 splits (up to exchange) must have one of the two ways;
// then the switch is a property of the class.  "strict" below counts only the first way, for information.
#include "s1p.h"
typedef std::array<u32, 3> Key;  // row, least column under the stabiliser of the row, parity
static Key keyOf(const Rows& R, u32 a, u32 a1, u32 b, int p) {
  u32 row, c;
  R.slotOf(a, a1, b, row, c);
  u32 m = c;
  R.forStab(row, c, [&](u32 c2) { m = std::min(m, c2); });
  return {row, m, (u32)p};
}
static int t1(const Rows& R, u32 a, u32 a1) { u32 row, c; R.slotOf(a, a1, scatter(0xff, FULL24 ^ a), row, c); return R.T1[row]; }
// how many of the 35 splits of the pair P have neither way; q = second pair (either of the other two), deep = all classes at distance 12
static int badSplits(const Rows& R, const std::map<Key, int>& deep, u32 P, u32 q, int par, int& strict) {
  int bad = 0;
  strict = 0;
  for (u32 m = 0; m < 128; m++) if (__builtin_popcount(m) == 3) {
    u32 sp = scatter(1 | m << 1, P);
    if (t1(R, P, sp) <= 7) continue;
    strict++;
    bad += deep.count(keyOf(R, P, sp, q, par));
  }
  return bad;
}
int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  REQUIRE(ac == 4 && !strcmp(av[1], "compare"), "usage: classes compare LAYER12 UNCOVERED");
  memCap(1.0);
  geomInit();
  Rows R;
  R.load();
  // own list
  struct X { u32 a, a1, b; int p, raw; };
  std::vector<X> own;
  {
    FILE* f = fopen((dataDir() + "/deepest.txt").c_str(), "r");
    REQUIRE(f, "deepest.txt");
    X x;
    while (fscanf(f, "%x %x %x %d %d", &x.a, &x.a1, &x.b, &x.p, &x.raw) == 5) own.push_back(x);
    fclose(f);
  }
  std::map<Key, int> mine;
  for (size_t i = 0; i < own.size(); i++) mine[keyOf(R, own[i].a, own[i].a1, own[i].b, own[i].p)] = i;
  REQUIRE(mine.size() == own.size(), "own list repeats a class");
  long raw = 0, odd = 0;
  for (auto& x : own) raw += x.raw, odd += x.p;
  printf("own list: %zu classes, raw %ld, %ld of odd parity\n", own.size(), raw, odd);
  // the author's list, decoded from the class numbers
  {
    std::vector<u32> rows;
    SubsetIndex<8> I8;
    for (u32 a : I8.set) { bool least = true; for (int g = 0; g < 48 && least; g++) least = SXI[g](a) >= a; if (least) rows.push_back(a); }
    std::vector<u32> s3, s7;
    for (u32 m = 0; m < 128; m++) if (__builtin_popcount(m) == 3) s3.push_back(m);
    for (u32 m = 0; m < 32768; m++) if (__builtin_popcount(m) == 7) s7.push_back(m);
    REQUIRE(s3.size() == 35 && s7.size() == 6435, "subsets");
    FILE* f = fopen(av[2], "rb");
    REQUIRE(f, "layer file");
    std::set<Key> his;
    u64 gi;
    size_t n = 0;
    while (fread(&gi, 8, 1, f) == 1) {
      u64 row = gi / 450450, slot = gi % 450450, key = slot >> 1;
      REQUIRE(row < rows.size(), "row number");
      u32 a = rows[row], a1 = scatter(1 | s3[key / 6435] << 1, a), b = scatter(1 | s7[key % 6435] << 1, FULL24 ^ a);
      his.insert(keyOf(R, a, a1, b, slot & 1)), n++;
    }
    fclose(f);
    size_t common = 0;
    for (auto& k : his) common += mine.count(k);
    printf("author's list: %zu numbers (%zu rows of canonical 8-sets), %zu different classes, %zu of them in the own list\n", n, rows.size(), his.size(), common);
    REQUIRE(his.size() == n && common == n && n == own.size(), "THE TWO LISTS DIFFER");
    printf("DEEPEST LAYER: both lists are the same set of classes\n");
  }
  // route switch
  std::vector<int> how(own.size()), str(own.size());
  std::vector<std::array<int, 3>> T(own.size());
  parFor(own.size(), 16, [&](size_t i, int) {
    const X& x = own[i];
    u32 c = FULL24 ^ x.a ^ x.b;
    int sb, sc;
    T[i] = {t1(R, x.a, x.a1) <= 7 ? 0 : 1, badSplits(R, mine, x.b, x.a, x.p, sb), badSplits(R, mine, c, x.a, x.p, sc)};
    REQUIRE(T[i][1] == badSplits(R, mine, x.b, c, x.p, sb), "exchange of the other two pairs");
    how[i] = !T[i][0] ? 0 : !T[i][1] ? 1 : !T[i][2] ? 2 : 3;
    str[i] = !T[i][0] ? 0 : !sb || !sc ? 1 : 3;
  });
  long n[4] = {0, 0, 0, 0}, w[4] = {0, 0, 0, 0}, sn[4] = {0, 0, 0, 0}, one = 0, both = 0;
  std::set<Key> open;
  FILE* g = fopen((dataDir() + "/uncovered_own.txt").c_str(), "w");
  REQUIRE(g, "output");
  for (size_t i = 0; i < own.size(); i++) {
    n[how[i]]++, w[how[i]] += own[i].raw, sn[str[i]]++;
    if (how[i]) one += !T[i][1] != !T[i][2], both += !T[i][1] && !T[i][2];
    if (how[i] == 3) open.insert(keyOf(R, own[i].a, own[i].a1, own[i].b, own[i].p)), fprintf(g, "%06x %06x %06x %d %d\n", own[i].a, own[i].a1, own[i].b, own[i].p, own[i].raw);
  }
  fclose(g);
  printf("ROUTE SWITCH: covered by the special pair %ld, else by another pair for every split %ld (exactly one other pair works %ld, both work %ld), left %ld classes (raw %ld)\n",
         n[0], n[1] + n[2], one, both, n[3], w[3]);
  printf("  for information, with T1 <= 7 as the only alternative route: %ld by the special pair, %ld by another pair, %ld left\n", sn[0], sn[1], sn[3]);
  {
    FILE* f = fopen(av[3], "r");
    REQUIRE(f, "uncovered file");
    std::set<Key> his;
    unsigned long long id;
    u32 a, a1, b;
    int p, r;
    size_t k = 0;
    while (fscanf(f, "%llu %x %x %x %d %d", &id, &a, &a1, &b, &p, &r) == 6) his.insert(keyOf(R, a, a1, b, p)), k++;
    fclose(f);
    printf("author's uncovered list: %zu lines, %zu classes; equal to the own list: %s\n", k, his.size(), his == open ? "YES" : "NO");
    REQUIRE(his == open, "uncovered lists differ");
  }
  printf("CLASSES PASSED  (%.0f s, peak %.2f GB)\n", secs(), memPeak / 1e9);
}
