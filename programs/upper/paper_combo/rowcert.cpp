// rowcert.cpp -- exact row certificates at budget 6 for stage-1' classes at OBTM distance 12 (12 + 6 = 18 for stages 1 + 2,
// then merged stage 3 <= 16 and the 3x3x3 <= 20: OBTM <= 54).
//
// A class x = (a, a1, b, par) at distance 12 is CERTIFIED if every real position with these centres has stages 1 + 2 within 18 OBTM moves:
// for every perfect matching M of the 24 wing places (the 12 edge pairs) some legal labelling S of M (a transversal with sgn(M, S) = par,
// 2,048 of them) reaches the stage-3 entry set G' within 6 moves after some shortest stage-1' word pi of x.  After pi (12 unit moves) the
// centres are at a target E; a whole-cube rotation q (free, even on wings) puts E's pair A on F/B, giving a column c (pattern, axis of B,
// par = 0).  With sigma = q o pi on wing places, the labelling S works iff sigma(S) lies in F_6(c).  So
//     U(x) = union over the words used of sigma^-1(F_6(c))
// and x is certified iff no matching has all of its legal labellings outside U(x).  Moves and rotations send legal labellings to legal
// labellings (sgn and par change by the same sign), and using only some of the words is sound.  Two tests:
//   PIGEONHOLE  fewer than 2,048 wing sets lie outside U(x) (each matching has 2,048 distinct legal labellings);
//   SEARCH      families.cpp's complete bad-matching search on U(x) with parity par finds none.
// F_6 is computed exactly by families.cpp (included unchanged, its main renamed): BFS on classes from G' in the merged coordinate.
// The words: random descents in the exact stage-1' table (stage1p_table.cpp), each step to a unit-move neighbour of value (v-1) mod 3.
//
//   clang++ -O3 -std=c++17 -mcpu=native -w -o "$TMPDIR/rowcert" rowcert.cpp
//   M12_MEMCAP=4000000000 M12_THREADS=6 nice -n 10 "$TMPDIR/rowcert" uncovered [words=2000] [search seconds=600]
//   ... "$TMPDIR/rowcert" sample <n> [words] [seconds]       the same on n classes of layer_12.bin; n = 17470 takes every class exactly
//     once, because the i-th class is number i * 2654435761 mod 17470 and the two numbers have no common factor.  This is the run of the paper.
// Reads S1P_DIR/stage1p_OBTM.tab, layer_12.bin, uncovered.txt; writes S1P_DIR/certs_<mode>.txt (one line per class; the words of every
// certified class follow it, 12 move numbers of ../up4.h each, so the certificate can be replayed).
#define main families_main
#include "families.cpp"
#undef main
#include "m12_tables.h"

//------------------------------------------------------------------------------------------ the stage-1' table index (as stage1p_table.cpp)
static const u32 NA = 35, NBB = 6435, PERROW = NA * NBB * 2, WPR = (PERROW + 31) / 32;
static vector<u32> U3of7, U7of15;
static vector<int> UM;
static vector<u64> TAB;
static string DIR;
static inline u32 keyOf(u32 A, u32 cA, u32 lA, u32 lC, u32 x1, u32 xb) {
  if (!(x1 & lA)) x1 ^= A;
  if (!(xb & lC)) xb ^= cA;
  return rankSet(pext24(x1, A) >> 1) * NBB + rankSet(pext24(xb, cA) >> 1);
}
static inline u64 canonIdx(u32 a, u32 a1, u32 b, int p) {
  u32 r = rankSet(a), cr = PMI.rc[r];
  int row = PMI.rowOf[cr], e = PMI.re[r];
  u32 A = U8[cr], cA = ALL ^ A, lA = A & -A, lC = cA & -cA;
  u32 x1 = SX[e](a1), xb = SX[e](b);
  const vector<u8>& S = PMI.stab[row];
  u32 best = keyOf(A, cA, lA, lC, x1, xb);
  for (size_t k = 1; k < S.size(); k++) best = min(best, keyOf(A, cA, lA, lC, SX[S[k]](x1), SX[S[k]](xb)));
  return (u64)row * PERROW + (u64)best * 2 + p;
}
static inline void decode(u64 gi, u32& a, u32& a1, u32& b, int& p) {
  u64 row = gi / PERROW;
  u32 s = gi % PERROW, key = s >> 1;
  p = s & 1;
  a = U8[PMI.rowRank[row]];
  a1 = pdep24(1 | U3of7[key / NBB] << 1, a);
  b = pdep24(1 | U7of15[key % NBB] << 1, ALL ^ a);
}
static inline int getg(u64 gi) {
  u64 row = gi / PERROW;
  u32 s = gi % PERROW;
  return TAB[row * WPR + s / 32] >> (s % 32 * 2) & 3;
}
static inline int val(const St& s) { return getg(canonIdx(s.a, s.a1, s.b, s.par)); }
static bool isTarget(const St& s) { return s.par == 0 && inSlice(s); }
static vector<u64> readU64(const string& p) {
  FILE* f = fopen(p.c_str(), "rb");
  CHECK(f, "cannot open %s", p.c_str());
  fseek(f, 0, SEEK_END);
  size_t n = ftell(f) / 8;
  fseek(f, 0, SEEK_SET);
  vector<u64> v(n);
  CHECK(fread(v.data(), 8, n, f) == n, "read %s", p.c_str());
  fclose(f);
  return v;
}
//------------------------------------------------------------------------------------------ certificates
static int ROT[24], NROT = 0;
struct Word {
  int c;          // column of the end point after the rotation
  u8 sigma[24];   // wing place map q o pi
  u8 mv[12];
};
// one random shortest word from x: returns false if the descent breaks (it never should)
static bool randomWord(St s, mt19937_64& rng, Word& W) {
  u8 P[24];
  for (int i = 0; i < 24; i++) P[i] = i;
  int v = val(s), steps = 0;
  CHECK(v == 0, "a depth-12 class must have value 0 (12 mod 3)");
  while (!isTarget(s)) {
    int w = (v + 2) % 3, cand[36], n = 0;
    for (int m : UM)
      if (val(applyMove(m, s)) == w) cand[n++] = m;
    if (!n || steps >= 12) return false;
    int m = cand[rng() % n];
    s = applyMove(m, s);
    for (int i = 0; i < 24; i++) P[i] = BMV[m].w[P[i]];
    W.mv[steps++] = m;
    v = w;
  }
  CHECK(steps == 12, "word of length %d from a depth-12 class", steps);
  int q = -1;
  for (int k = 0; k < NROT && q < 0; k++)
    if (SX[ROT[k]](s.a) == FBs) q = ROT[k];
  CHECK(q >= 0, "no rotation to F/B");
  St t{SX[q](s.a), SX[q](s.a1), SX[q](s.b), 0, s.par};
  CHECK(isTarget(t) && t.par == 0, "end point is not a target");
  W.c = colOf(t.a1, t.b, 0);
  for (int i = 0; i < 24; i++) W.sigma[i] = SYM[q].w[P[i]];
  return true;
}
struct Result {
  string line;
  vector<Word> used;
  int kind;  // 0 pigeonhole, 1 search, 2 bad matching, 3 undecided
};
static Result certify(u64 gi, int maxWords, double sec, const vector<u32>& B) {
  St x{};
  int p;
  decode(gi, x.a, x.a1, x.b, p);
  x.par = p;
  mt19937_64 rng(gi * 0x9E3779B97F4A7C15ull + 12345);
  vector<u64> U(WORDS, 0);
  set<pair<int, string>> seen;
  vector<Word> used;
  u64 covered = 0;
  int tries = 0;
  auto addWord = [&](const Word& W) {
    u8 inv[24];
    for (int i = 0; i < 24; i++) inv[W.sigma[i]] = i;
    MT T = mkT(inv);
    const u64* F = &bmHi[(size_t)W.c * WORDS];
    for (size_t wi = 0; wi < WORDS; wi++)
      for (u64 z = F[wi]; z; z &= z - 1) {
        u32 r = wi * 64 + __builtin_ctzll(z);
        u32 q = rankSet(T(U12[r]));
        U[q >> 6] |= 1ull << (q & 63);
      }
    covered = 0;
    for (size_t wi = 0; wi < WORDS; wi++) covered += __builtin_popcountll(U[wi]);
  };
  char buf[400];
  // grow the union until the pigeonhole test passes or maxWords distinct words are used
  while ((int)used.size() < maxWords && tries < 20 * maxWords) {
    tries++;
    Word W;
    CHECK(randomWord(x, rng, W), "descent failed for class %llu", (unsigned long long)gi);
    if (!seen.insert({W.c, string((char*)W.sigma, 24)}).second) continue;
    used.push_back(W);
    addWord(W);
    if (NWS - covered < 2048) {
      snprintf(buf, sizeof buf, "%llu par %d CERT pigeonhole: %zu words, %llu wing sets outside U (< 2048)", (unsigned long long)gi, p,
               used.size(), (unsigned long long)(NWS - covered));
      return {buf, used, 0};
    }
  }
  Search S;
  double t0 = el();
  S.bm = U.data();
  S.p = p;
  for (int i = 0; i < 24; i++) S.ord[i] = i;
  S.deadline = el() + sec;
  S.all(B);
  if (S.bad) {
    int n = snprintf(buf, sizeof buf, "%llu par %d BAD MATCHING with %zu words (%llu outside U):", (unsigned long long)gi, p, used.size(),
                     (unsigned long long)(NWS - covered));
    for (int i = 0; i < 12; i++) n += snprintf(buf + n, sizeof buf - n, " %d-%d", S.badS[i], S.badT[i]);
    return {buf, used, 2};
  }
  snprintf(buf, sizeof buf, "%llu par %d %s: %zu words, %llu wing sets outside U, search %.1fs %llu nodes", (unsigned long long)gi, p,
           S.over ? "UNDECIDED (time limit)" : "CERT search (complete, no bad matching)", used.size(), (unsigned long long)(NWS - covered),
           el() - t0, (unsigned long long)S.nodes);
  return {buf, used, S.over ? 3 : 1};
}
int main(int ac, char** av) {
  CHECK(ac >= 2, "usage: rowcert uncovered|sample N [words] [seconds]");
  string mode = av[1];
  int ai = 2;
  long nSample = mode == "sample" ? atol(av[ai++]) : 0;
  int maxWords = ac > ai ? atoi(av[ai]) : 2000;
  double sec = ac > ai + 1 ? atof(av[ai + 1]) : 600;
  setvbuf(stdout, 0, _IOLBF, 0);
  // F_5 (bmLo) and F_6 (bmHi) for all 48 columns, by families.cpp (it also sets up geometry, AXM, P12X, LOWS and the watchdog)
  {
    const char* fa[] = {"families", "1", "6", "24"};
    CHECK(families_main(4, (char**)fa) == 0, "families");
  }
  if (const char* e = getenv("M12_THREADS")) NT = atoi(e);
  for (int m = 0; m < NBM; m++)
    if (moveCost(BMV[m], 1) == 1) UM.push_back(m);
  CHECK(UM.size() == 36, "unit moves");
  for (int q = 0; q < 48; q++)
    if (SDET[q] == 1) ROT[NROT++] = q;
  for (int k = 0; k < NROT; k++) CHECK(permSign(SYM[ROT[k]].w, 24) == 0, "odd rotation");
  U3of7 = unrankList(7, 3);
  U7of15 = unrankList(15, 7);
  PMI.init();
  DIR = getenv("S1P_DIR") ? string(getenv("S1P_DIR")) : cubeData("stage1p_obtm");
  TAB.assign(PMI.rowRank.size() * (size_t)WPR, 0);
  {
    FILE* f = fopen((DIR + "/stage1p_OBTM.tab").c_str(), "rb");
    CHECK(f && fread(TAB.data(), 8, TAB.size(), f) == TAB.size(), "cannot read the table");
    fclose(f);
  }
  vector<u64> rows;
  if (mode == "uncovered") {
    FILE* f = fopen((DIR + "/uncovered.txt").c_str(), "r");
    CHECK(f, "uncovered.txt");
    unsigned long long g;
    char rest[256];
    while (fscanf(f, "%llu", &g) == 1) {
      rows.push_back(g);
      CHECK(fgets(rest, sizeof rest, f), "uncovered.txt line");
    }
    fclose(f);
  } else if (mode == "sample") {
    vector<u64> L = readU64(DIR + "/layer_12.bin");
    for (long i = 0; i < nSample; i++) rows.push_back(L[(i * 2654435761ull) % L.size()]);
  } else
    die("unknown mode %s", mode.c_str());
  // sanity: every row is a depth-12 class (value 0 and in layer_12.bin)
  vector<u64> L12 = readU64(DIR + "/layer_12.bin");
  for (u64 g : rows) CHECK(binary_search(L12.begin(), L12.end(), g) && getg(g) == 0, "class %llu is not at depth 12", (unsigned long long)g);
  printf("\nrowcert %s: %zu classes, at most %d words each, search limit %.0f s, %d threads  (%.0fs, %.2f GB)\n", mode.c_str(), rows.size(),
         maxWords, sec, NT, el(), footprint() / 1e9);
  vector<u32> B = ballots();
  vector<Result> R(rows.size());
  atomic<int> done(0);
  par(rows.size(), 1, [&](size_t a, size_t b, int) {
    for (size_t i = a; i < b; i++) {
      R[i] = certify(rows[i], maxWords, sec, B);
      int d = ++done;
      if (d % 50 == 0 || R[i].kind >= 2) printf("  [%d/%zu %.0fs] %s\n", d, rows.size(), el(), R[i].line.c_str());
    }
  });
  int cnt[4] = {};
  size_t wmax = 0, wsum = 0;
  string out = DIR + "/certs_" + mode + ".txt";
  FILE* f = fopen(out.c_str(), "w");
  CHECK(f, "cannot write %s", out.c_str());
  for (auto& r : R) {
    cnt[r.kind]++;
    if (r.kind <= 1) wmax = max(wmax, r.used.size()), wsum += r.used.size();
    fprintf(f, "%s\n", r.line.c_str());
    if (r.kind <= 1)
      for (auto& W : r.used) {
        fprintf(f, "  word");
        for (int k = 0; k < 12; k++) fprintf(f, " %d", W.mv[k]);
        fprintf(f, "\n");
      }
  }
  fclose(f);
  printf("RESULT %s: %zu classes: %d CERT by pigeonhole, %d CERT by complete search, %d with a BAD MATCHING, %d UNDECIDED; words per "
         "certified class: mean %.1f, max %zu  (%.0fs, %.2f GB)\nwrote %s\n", mode.c_str(), rows.size(), cnt[0], cnt[1], cnt[2], cnt[3],
         cnt[0] + cnt[1] ? (double)wsum / (cnt[0] + cnt[1]) : 0.0, wmax, el(), footprint() / 1e9, out.c_str());
}
