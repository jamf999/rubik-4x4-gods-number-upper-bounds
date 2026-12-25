// certs.h -- classes, canonical forms, the authors' class numbers, families as lists, and the wing sets reached by a certificate (used by cert.cpp and
// solve.cpp; what a certificate proves is explained at the head of cert.cpp).
#pragma once
#include "fam.h"
#include "pairs.h"
static const int BUDGET = 16;

static u64 canon(const Conf& c) {  // least key over the 48 symmetries, exchange of P's colours, exchange of the two other pairs
  u64 best = ~0ull;
  for (int g = 0; g < 48; g++) for (int e = 0; e < 4; e++) {
    Conf d{SX[g](c.a), SX[g](c.a1), SX[g](c.b), c.p};
    if (e & 1) d.a1 = d.a ^ d.a1;
    if (e & 2) d.b = FULL24 ^ d.a ^ d.b;
    best = std::min(best, confKey(d));
  }
  return best;
}
static void checkSymmetric() {  // the starts of merged stage 3 are closed under everything used in canon()
  std::set<std::pair<u64, u32>> st;
  for (const Conf& c : start3Confs()) for (u32 S : {LOWax[axisOf(c.a)], FULL24 ^ LOWax[axisOf(c.a)]}) st.insert({confKey(c), S});
  REQ(st.size() == 144, "starts");
  for (const Conf& c : start3Confs()) for (u32 S : {LOWax[axisOf(c.a)], FULL24 ^ LOWax[axisOf(c.a)]}) for (int g = 0; g < 48; g++) for (int e = 0; e < 4; e++) {
    Conf d{SX[g](c.a), SX[g](c.a1), SX[g](c.b), c.p};
    if (e & 1) d.a1 = d.a ^ d.a1;
    if (e & 2) d.b = FULL24 ^ d.a ^ d.b;
    REQ(st.count({confKey(d), SW[g](S)}), "the starts of merged stage 3 are not symmetric");
  }
  for (int g = 0; g < 48; g++) REQ(SG[g].wodd == 0, "an odd symmetry");
  printf("the 144 starts of merged stage 3 are closed under the 48 symmetries and both exchanges; all symmetries are even on the wing places\n");
}

// ---------------------------------------------------------------------------------------------- the authors' class numbers
static u32 theirA[15582], toMine[24];
static vector<u32> s3, s7;
static void readMap(const char* path) {  // my spot of their spot i; their rows are the orbits of 8-sets, by increasing least mask in their numbering
  FILE* f = fopen(path, "r");
  REQ(f, "map");
  int c[24], inv[24];
  for (int i = 0; i < 24; i++) REQ(fscanf(f, "%d", &c[i]) == 1 && c[i] >= 0 && c[i] < 24, "map"), toMine[i] = c[i], inv[c[i]] = i;
  fclose(f);
  static SetMap sym[48];
  for (int g = 0; g < 48; g++) { u8 q[24]; for (int i = 0; i < 24; i++) q[i] = inv[SG[g].x[c[i]]]; sym[g].make(q); }
  vector<u8> seen((size_t)1 << 21, 0);
  int n = 0;
  for (u32 m = 0; m < 1u << 24; m++) if (__builtin_popcount(m) == 8 && !(seen[m >> 3] >> (m & 7) & 1)) {
    REQ(n < 15582, "too many rows");
    theirA[n++] = m;
    for (int g = 0; g < 48; g++) { const u32 v = sym[g](m); seen[v >> 3] |= 1 << (v & 7); }
  }
  REQ(n == 15582, "%d rows", n);
  for (u32 v = 0; v < 128; v++) if (__builtin_popcount(v) == 3) s3.push_back(v);
  for (u32 v = 0; v < 32768; v++) if (__builtin_popcount(v) == 7) s7.push_back(v);
  REQ(s3.size() == 35 && s7.size() == 6435, "subsets");
}
static u32 mine(u32 m) { u32 r = 0; for (int i = 0; i < 24; i++) if (m >> i & 1) r |= 1u << toMine[i]; return r; }
static Conf decode(u64 gi) {
  const u64 row = gi / 450450, rest = gi % 450450, key = rest / 2;
  REQ(row < 15582, "class number");
  const u32 a = theirA[row];
  return {mine(a), mine(scatter(1 | s3[key / 6435] << 1, a)), mine(scatter(1 | s7[key % 6435] << 1, FULL24 ^ a)), (int)(rest & 1)};
}
static int unitOf(int m) {  // their move 21*axis + 3*block + t-1, blocks 00 01 11 12 22 23 33 -> my unit move; blocks of two layers are refused
  REQ(m >= 0 && m < 63 && !((m / 3 % 7) & 1), "move %d is not a turn of a single layer", m);
  return 12 * (m / 21) + 3 * ((m / 3 % 7) / 2) + m % 3;
}

// ---------------------------------------------------------------------------------------------- families as lists, one per start configuration
struct FamList { vector<u32> v; };
static std::map<std::pair<u64, int>, FamList> FAM;
static void fillFamilies(int lo, int hi) {
  const vector<Conf> st = start3Confs();
  struct Job { Conf c; int n; };
  vector<Job> jobs;
  for (const Conf& c : st) for (int n = lo; n <= hi; n++) jobs.push_back({c, n}), FAM[{confKey(c), n}];
  parallel(jobs.size(), 1, [&](size_t i, int) {
    SetBits b(SBW, 0);
    family(jobs[i].c, jobs[i].n, b);
    vector<u32>& v = FAM.find({confKey(jobs[i].c), jobs[i].n})->second.v;
    for (size_t j = 0; j < SBW; j++) for (u64 x = b[j]; x; x &= x - 1) v.push_back(j << 6 | __builtin_ctzll(x));
  });
  for (int n = lo; n <= hi; n++) { std::map<size_t, int> h; for (const Conf& c : st) h[FAM[{confKey(c), n}].v.size()]++; printf("F_%d: number of sets (number of the 72 start configurations):", n); for (auto& x : h) printf(" %zu (%d)", x.first, x.second); printf("\n"); }
}
struct Cert { u64 gi; Conf c; vector<vector<u8>> w; };
// R of a certificate; every word must end in a start configuration and leave at least 3 moves
static void reachOf(const Cert& ct, SetBits& R) {
  std::fill(R.begin(), R.end(), 0);
  static thread_local SetMap back;
  for (const auto& w : ct.w) {
    Conf c = ct.c;
    u8 pl[24], in[24];
    for (int i = 0; i < 24; i++) pl[i] = i;
    for (int u : w) { c = moveConf(c, u); for (int i = 0; i < 24; i++) pl[i] = MV[u].w[pl[i]]; }
    REQ(start3Conf(c), "a word of class %llu does not end in a start of merged stage 3", ct.gi);
    const auto it = FAM.find({confKey(c), BUDGET - (int)w.size()});
    REQ(it != FAM.end(), "class %llu: a word of %zu moves", ct.gi, w.size());
    for (int i = 0; i < 24; i++) in[pl[i]] = i;
    back.make(in);
    for (u32 S : it->second.v) sbPut(R, back(S));
  }
}
static vector<Cert> readCerts(const vector<string>& files) {
  vector<Cert> v;
  for (const string& fn : files) {
    FILE* f = fopen(fn.c_str(), "r");
    REQ(f, "cannot open %s", fn.c_str());
    static char l[4096];
    size_t n = 0, say = 0;
    while (fgets(l, sizeof l, f)) {
      REQ(strchr(l, '\n'), "long line");
      if (!strncmp(l, "  word ", 7)) {
        REQ(n > 0, "word before a class");
        vector<u8> w;
        char* s = l + 7;
        while (true) { char* e; const long m = strtol(s, &e, 10); if (e == s) break; w.push_back(unitOf(m)), s = e; }
        v.back().w.push_back(w);
        continue;
      }
      if (n) REQ(v.back().w.size() == say, "class %llu: %zu words, %zu announced", v.back().gi, v.back().w.size(), say);
      unsigned long long gi;
      int d, p, B;
      const char* b = strstr(l, "budget");
      REQ(b && sscanf(l, "%llu d %d par %d CERT", &gi, &d, &p) == 3 && sscanf(b, "budget %d, %zu words", &B, &say) == 2, "line not understood: %s", l);
      Cert c;
      c.gi = gi, c.c = decode(gi), n++;
      REQ(c.c.p == p, "class %llu: parity", gi);
      v.push_back(c);
    }
    if (n) REQ(v.back().w.size() == say, "last class: words");
    fclose(f);
    printf("%s: %zu certificates\n", fn.c_str() + fn.rfind('/') + 1, n);
  }
  return v;
}
// own certificates: "C a a1 b p number-of-words", then "  word" lines with three digits per move (axis, layer, quarter turns)
static vector<Cert> readOwn(const char* path) {
  FILE* f = fopen(path, "r");
  REQ(f, "WORDS");
  vector<Cert> v;
  static char l[4096];
  size_t say = 0;
  while (fgets(l, sizeof l, f)) {
    Cert c;
    if (l[0] == 'C') {
      REQ(v.empty() || v.back().w.size() == say, "number of words");
      REQ(sscanf(l, "C %u %u %u %d %zu", &c.c.a, &c.c.a1, &c.c.b, &c.c.p, &say) == 5, "class line");
      REQ(__builtin_popcount(c.c.a) == 8 && __builtin_popcount(c.c.a1) == 4 && !(c.c.a1 & ~c.c.a) && __builtin_popcount(c.c.b) == 8 && !(c.c.b & c.c.a) && (c.c.p == 0 || c.c.p == 1), "not a class");
      c.gi = v.size(), v.push_back(c);
      continue;
    }
    REQ(!strncmp(l, "  word", 6) && !v.empty(), "line");
    vector<u8> w;
    char* s = l + 6;
    while (true) { char* e; const long m = strtol(s, &e, 10); if (e == s) break; const int a = m / 100, y = m / 10 % 10, t = m % 10; REQ(a < 3 && y < 4 && t >= 1 && t <= 3, "move %ld", m); w.push_back(12 * a + 3 * y + t - 1), s = e; }
    v.back().w.push_back(w);
  }
  REQ(!v.empty() && v.back().w.size() == say, "number of words");
  fclose(f);
  return v;
}
