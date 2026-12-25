// cert.cpp -- row certificates "12 + 6" for classes at stage 1' distance 12, with the reviewer's own table, families and geometry.
//
// Class x = (a, a1, b, p).  A word of unit moves of length 12 from x to a stage 1' target, followed by a rotation q that puts the special
// pair on the z axis, gives a column c (parity 0) and a map s of wing places.  A labelling S of the wings (12 of the 24 places) is good
// if s(S) is within 6 unit moves of the stage 3 entry set in column c.  G(x) = all S good for at least one word used.  If fewer than
// 2,048 of the 2,704,156 sets are not in G(x), then for EVERY pairing of the wings one of its 2,048 (different) legal labellings is good,
// so stages 1 + 2 need at most 12 + 6.  Words may be any 12-move words to a target; using few of them can only make G smaller.
//
//   cert author CERTS UNCOVERED UP4MAP    re-check the author's certificates: every word replayed on raw states, residual recounted
//   cert own FILE FROM TO [MAXWORDS]      certify the classes FROM..TO-1 of FILE (lines "a a1 b p ...", hex masks) with own words
// Files in RV_DATA (rows.bin, s1p.tab, families cache famD.bin written by b7).
#include "fam.h"
#include "match.h"
#include "s1p.h"
static const size_t NW = 2704156, NWW = NW / 64 + 1;
static std::vector<std::vector<u64>> F6(24);        // bitmap per even column: within 6
static std::vector<std::vector<u32>> F6L(24);       // the same as lists of sets
static SubsetIndex<12>* RK;
static void loadFamilies() {
  RK = new SubsetIndex<12>();
  REQUIRE(RK->set.size() == NW, "wing sets");
  FILE* f = fopen((dataDir() + "/famD.bin").c_str(), "rb");
  REQUIRE(f, "famD.bin missing: run b7 with RV_DCACHE first");
  std::vector<u8> D(NW);
  for (int c = 0; c < NCOL; c++) {
    REQUIRE(fread(D.data(), 1, NW, f) == NW, "famD.bin");
    if (c & 1) continue;
    F6[c / 2].assign(NWW, 0);
    for (size_t w = 0; w < NW; w++) if (D[w] <= 6) F6[c / 2][w / 64] |= 1ull << (w % 64), F6L[c / 2].push_back(RK->set[w]);
  }
  fclose(f);
}
struct State { u32 a, a1, b; int p; };
// replays a word on the raw state; fills the wing map (with the final rotation to the z axis) and the column; false if it does not end at a target
static bool replayWord(const State& x, const int* word, int len, Perm& s, int& col) {
  State t = x;
  for (int i = 0; i < 24; i++) s[i] = i;
  for (int k = 0; k < len; k++) {
    int u = word[k];
    t.a = UX[u](t.a), t.a1 = UX[u](t.a1), t.b = UX[u](t.b), t.p ^= UODD[u];
    const Perm& m = MV[UNIT[u]].a.w;
    for (int i = 0; i < 24; i++) s[i] = m[s[i]];
  }
  if (!Rows::isTarget(t.a, t.a1, t.b, t.p)) return false;
  for (int q : ROTS) if (SXI[q](t.a) == AX[2]) {
    col = columnOf(AX[2], SXI[q](t.a1), SXI[q](t.b), 0);
    REQUIRE(col >= 0, "column of a target");
    for (int i = 0; i < 24; i++) s[i] = SYMS[q].a.w[s[i]];
    return true;
  }
  fail("no rotation to the z axis");
}
// the good set as a bitmap of what is still missing; the first words walk over the family, later ones only test the missing sets
struct Residual {
  std::vector<u64> miss;
  std::vector<u32> list;  // sets still missing, once few
  size_t left = NW;
  bool listed = false;
  Residual() : miss(NWW, ~0ull) { miss[NWW - 1] = (1ull << (NW % 64)) - 1; }
  void add(const Perm& s, int col) {
    const auto& L = F6L[col / 2];
    if (!listed) {
      Img back(inverseOf(s));
      for (u32 w : L) { u32 r = (*RK)(back(w)); u64 b = 1ull << (r % 64); if (miss[r / 64] & b) miss[r / 64] ^= b, left--; }
      if (left < 400000) { listed = true; for (size_t i = 0; i < NWW; i++) for (u64 z = miss[i]; z; z &= z - 1) list.push_back(RK->set[i * 64 + __builtin_ctzll(z)]); REQUIRE(list.size() == left, "list"); }
    } else {
      Img fwd(s);
      const u64* B = F6[col / 2].data();
      size_t k = 0;
      for (u32 w : list) { u32 r = (*RK)(fwd(w)); if (!(B[r / 64] >> (r % 64) & 1)) list[k++] = w; }
      list.resize(k), left = k;
    }
  }
};
static std::vector<State> readClasses(const char* fn, int skip) {  // skip = number of leading fields to ignore
  FILE* f = fopen(fn, "r");
  REQUIRE(f, "cannot open %s", fn);
  char line[512];
  std::vector<State> v;
  while (fgets(line, sizeof line, f)) {
    char* s = line;
    for (int k = 0; k < skip; k++) { while (*s == ' ') s++; while (*s && *s != ' ') s++; }
    State x;
    REQUIRE(sscanf(s, "%x %x %x %d", &x.a, &x.a1, &x.b, &x.p) == 4, "line: %s", line);
    v.push_back(x);
  }
  fclose(f);
  return v;
}
static void author(const char* certs, const char* unc, const char* mapf) {
  int X[24], W[24], M[63];
  FILE* f = fopen(mapf, "r");
  REQUIRE(f && fscanf(f, " X") == 0, "map");
  for (int& i : X) REQUIRE(fscanf(f, "%d", &i) == 1, "map");
  REQUIRE(fscanf(f, " W") == 0, "map");
  for (int& i : W) REQUIRE(fscanf(f, "%d", &i) == 1, "map");
  REQUIRE(fscanf(f, " M") == 0, "map");
  for (int& i : M) REQUIRE(fscanf(f, "%d", &i) == 1, "map");
  fclose(f);
  int unitOf[63];
  for (int m = 0; m < 63; m++) { unitOf[m] = -1; for (int u = 0; u < 36; u++) if (UNIT[u] == M[m]) unitOf[m] = u; }
  auto tr = [&](u32 m) { u32 r = 0; for (int i = 0; i < 24; i++) if (m >> i & 1) r |= 1u << X[i]; return r; };
  std::map<unsigned long long, State> cls;
  {
    FILE* g = fopen(unc, "r");
    REQUIRE(g, "uncovered");
    unsigned long long id;
    u32 a, a1, b;
    int p, w;
    while (fscanf(g, "%llu %x %x %x %d %d", &id, &a, &a1, &b, &p, &w) == 6) cls[id] = {tr(a), tr(a1), tr(b), p};
    fclose(g);
  }
  struct Job { unsigned long long id; State x; std::vector<std::array<int, 12>> words; long claimed; };
  std::vector<Job> J;
  {
    FILE* g = fopen(certs, "r");
    REQUIRE(g, "certs");
    char line[1024];
    while (fgets(line, sizeof line, g)) {
      if (line[0] >= '0' && line[0] <= '9') {
        unsigned long long id = strtoull(line, 0, 10);
        REQUIRE(cls.count(id) && strstr(line, "CERT"), "class %llu", id);
        const char* q = strstr(line, "words, ");
        J.push_back({id, cls[id], {}, q ? atol(q + 7) : -1});
      } else {
        std::array<int, 12> w;
        char* s = strstr(line, "word");
        REQUIRE(s, "line");
        s += 4;
        for (int& m : w) { long v = strtol(s, &s, 10); REQUIRE(v >= 0 && v < 63 && unitOf[v] >= 0, "move %ld is not a unit move", v); m = unitOf[v]; }
        while (*s == ' ' || *s == '\n') s++;
        REQUIRE(!*s, "word longer than 12");
        J.back().words.push_back(w);
      }
    }
    fclose(g);
  }
  size_t words = 0;
  for (auto& j : J) words += j.words.size();
  std::set<unsigned long long> ids;
  for (auto& j : J) ids.insert(j.id);
  printf("%zu certificates for %zu different classes (of %zu listed), %zu words  (%.0f s, %.2f GB)\n", J.size(), ids.size(), cls.size(), words, secs(), memNow() / 1e9);
  REQUIRE(ids.size() == J.size() && ids.size() == cls.size(), "class lists");
  std::atomic<long> pass(0), badWord(0), differ(0), worst(0);
  parFor(J.size(), 1, [&](size_t i, int) {
    Residual R;
    for (auto& w : J[i].words) {
      Perm s;
      int col;
      if (!replayWord(J[i].x, w.data(), 12, s, col)) { badWord++; continue; }
      R.add(s, col);
    }
    if (R.left < 2048) pass++;
    if ((long)R.left != J[i].claimed) differ++;
    long c = worst;
    while ((long)R.left > c && !worst.compare_exchange_weak(c, R.left)) {}
  });
  printf("AUTHOR'S CERTIFICATES: %ld of %zu leave fewer than 2,048 wing sets (largest residual %ld); %ld words do not end at a target; %ld residuals "
         "differ from the author's figure  (%.0f s, peak %.2f GB)\n", pass.load(), J.size(), worst.load(), badWord.load(), differ.load(), secs(), memPeak / 1e9);
}
static int CONJ[48][36];  // CONJ[g][u] = unit move g u g^-1
static int MUL[48][48];   // first g then h
static void own(const char* file, size_t from, size_t to, int maxWords) {
  Rows R;
  R.load();
  TableFile T(R.n);
  for (int g = 0; g < 48; g++) {
    for (int u = 0; u < 36; u++) {
      CONJ[g][u] = -1;
      for (int v = 0; v < 36; v++) if (sameAction(compose(MV[UNIT[u]].a, SYMS[g].a), compose(SYMS[g].a, MV[UNIT[v]].a))) CONJ[g][u] = v;
      REQUIRE(CONJ[g][u] >= 0, "conjugation");
    }
    for (int h = 0; h < 48; h++) {
      MUL[g][h] = -1;
      for (int k = 0; k < 48; k++) if (sameAction(compose(SYMS[g].a, SYMS[h].a), SYMS[k].a)) MUL[g][h] = k;
      REQUIRE(MUL[g][h] >= 0, "product");
    }
  }
  std::vector<State> C = readClasses(file, 0);
  to = std::min(to, C.size());
  printf("certifying classes %zu..%zu of %zu with own words, at most %d each  (%.0f s, %.2f GB)\n", from, to, C.size(), maxWords, secs(), memNow() / 1e9);
  std::atomic<long> pass(0), wordsAll(0), worst(0), worstWords(0);
  std::mutex mu;
  std::vector<std::string> rest;
  char nm[64];
  snprintf(nm, sizeof nm, "/own_%zu_%zu.txt", from, to);
  FILE* out = fopen((dataDir() + nm).c_str(), "w");
  REQUIRE(out, "output");
  parFor(to - from, 1, [&](size_t z, int) {
    const State x = C[from + z];
    std::mt19937_64 rng(0xD1B54A32D192ED03ull * (from + z + 1));
    Residual Q;
    std::set<std::array<u8, 25>> seen;
    std::vector<std::array<int, 12>> used;
    long tries = 0;
    u32 row0, c0;
    int g0 = R.slotOf(x.a, x.a1, x.b, row0, c0) % 48;
    while (Q.left >= 2048 && (int)used.size() < maxWords && tries < 50L * maxWords) {
      tries++;
      // random descent in the table, on slots; G = symmetry taking the current raw state to the row representative
      u32 row = row0, c = c0;
      int G = g0, p = x.p, v = 0;
      std::array<int, 12> w;
      for (int k = 0; k < 12; k++) {
        int cand[36], n = 0;
        struct { u32 row, c; int G; } nx[36];
        u32 b = scatter(R.colMask[c], FULL24 ^ R.a[row]);
        for (int u = 0; u < 36; u++) {
          u32 e = R.nb[(size_t)row * 36 + u], r2 = e >> 7;
          int g = (e & 127) % 48;
          u32 c2 = R.colIdx[gather(SXI[g](UX[u](b)), FULL24 ^ R.a[r2])];
          if (Rows::get(T.t + (size_t)r2 * ROWW + (p ^ UODD[u]) * COLW, c2) == (v + 2) % 3) nx[n] = {r2, c2, MUL[G][g]}, cand[n++] = u;
        }
        REQUIRE(n > 0, "descent stuck");
        int i = rng() % n, u = cand[i];
        w[k] = CONJ[R.inv[G]][u];  // the raw move: G^-1 u G
        p ^= UODD[u], v = (v + 2) % 3, row = nx[i].row, c = nx[i].c, G = nx[i].G;
      }
      Perm s;
      int col;
      REQUIRE(replayWord(x, w.data(), 12, s, col), "own word does not end at a raw target");  // checked on raw states, not on the table
      std::array<u8, 25> key;
      std::copy(s.begin(), s.end(), key.begin());
      key[24] = col;
      if (!seen.insert(key).second) continue;
      used.push_back(w);
      Q.add(s, col);
    }
    wordsAll += used.size();
    long c = worstWords;
    while ((long)used.size() > c && !worstWords.compare_exchange_weak(c, used.size())) {}
    if (Q.left < 2048) {
      pass++;
      long d = worst;
      while ((long)Q.left > d && !worst.compare_exchange_weak(d, Q.left)) {}
    }
    char buf[200];
    snprintf(buf, sizeof buf, "%zu %06x %06x %06x %d words %zu residual %zu %s", from + z, x.a, x.a1, x.b, x.p, used.size(), Q.left, Q.left < 2048 ? "PIGEONHOLE" : "OPEN");
    std::lock_guard<std::mutex> l(mu);
    fprintf(out, "%s\n", buf);
    if (Q.left >= 2048) rest.push_back(buf);
  });
  fclose(out);
  printf("OWN CERTIFICATES %zu..%zu: %ld certified by pigeonhole (largest residual %ld), %zu open; words per class: mean %.0f, max %ld  (%.0f s, peak %.2f GB)\n", from, to,
         pass.load(), worst.load(), rest.size(), (double)wordsAll / (to - from), worstWords.load(), secs(), memPeak / 1e9);
  for (size_t i = 0; i < rest.size() && i < 10; i++) printf("  open: %s\n", rest[i].c_str());
}
int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  REQUIRE(ac >= 2, "usage: cert author ... | own ...");
  std::string m = av[1];
  memCap(2.0);
  geomInit();
  loadFamilies();
  if (m == "author" && ac == 5) author(av[2], av[3], av[4]);
  else if (m == "own" && ac >= 5) own(av[2], atol(av[3]), atol(av[4]), ac > 5 ? atoi(av[5]) : 3000);
  else fail("usage");
}
