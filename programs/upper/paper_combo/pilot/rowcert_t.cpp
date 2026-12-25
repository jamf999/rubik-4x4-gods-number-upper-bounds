// rowcert_t.cpp -- exact row certificates for a list of stage-1' classes (absolute path), SSTM or BTM, for any T: stages 1+2 <= T.  The classes
// lie beyond the route p12 (distance d <= T - 7, then 7 by the families).  The paper uses SSTM with T = 16 (Computation 8.6).  It generalises
// ../rowcert.cpp (OBTM, T = 18).
// With the families F_5, F_6 of ../families.cpp a class at p12 distance d can be certified only for budget T - d in {5, 6}: d = 10 and 11
// for T = 16.  Other classes are reported as "no family".
//
//   clang++ -O3 -std=c++17 -mcpu=native -w -o "$TMPDIR/pilot_bin/rowcert_t" rowcert_t.cpp
//   M12_MEMCAP=5000000000 M12_THREADS=6 nice -n 10 "$TMPDIR/pilot_bin/rowcert_t" SSTM|BTM <T> <list> sample <n> [words=3000] [seconds=120] [seed]
// Reads <S1P_DIR or $CUBE_DATA/stage1p_<metric>>/stage1p_<METRIC>.tab; writes <list>.certs_sample<n>_seed<seed>.txt.
//
// A class x = (a, a1, b, par) at stage-1' distance d is CERTIFIED if every real position with these centres has stages 1 + 2 within T:
// for every perfect matching M of the 24 wing places some legal labelling S of M reaches G' within T - d moves after some shortest
// stage-1' word pi of x.  After pi the centres are at a target E; a rotation q puts E's pair A on F/B, giving a column c; with
// sigma = q o pi on wing places the labelling S works iff sigma(S) lies in F_{T-d}(c).  So U(x) = union over the words used of
// sigma^-1(F_{T-d}(c)), and x is certified iff no matching has all of its legal labellings outside U(x): PIGEONHOLE (fewer than 2,048
// wing sets outside U(x)) or SEARCH (families.cpp's complete bad-matching search on U(x) with parity par finds none).
// F_5 and F_6 come from families.cpp (included, main renamed) for the metric; the words from random descents in the metric's
// exact stage-1' table (s1p_metric.cpp), each step a unit move to a neighbour of value (v-1) mod 3 (unit moves: SSTM single layers, BTM
// all 63; a word of d unit moves costs d in the metric).  Phase 1 uses shortest words (budget T - d); if their union fails, phase 2 adds
// 'detour' words of length d + 1 (a unit move to a neighbour at the same distance, then a shortest word) with budget T - d - 1.
// Word sampling stops after maxWords new words or RC_STALL (default 3000) tries without a new word.
// The output file has one line per class, followed by its words.
#define main families_main
#include "../families.cpp"
#undef main
#include "../m12_tables.h"

static const u32 NA = 35, NBB = 6435, PERROW = NA * NBB * 2, WPR = (PERROW + 31) / 32;
static vector<u32> U3of7, U7of15;
static vector<int> UM;
static vector<u64> TAB;
static string DIR;
static int T, L;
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
static int depthOf(u64 gi) {  // classes in uncovered.bin lie beyond L; the table gives d mod 3
  int v = getg(gi);
  CHECK(v != 3, "unvisited class");
  return L + 1 + ((v - (L + 1)) % 3 + 3) % 3;
}
//------------------------------------------------------------------------------------------ certificates
static int ROT[24], NROT = 0;
struct Word {
  int c, len;
  u8 sigma[24];
  u8 mv[16];
};
// a random word from x to a target: 'detour' = 0: a shortest word (d unit moves); 1: first a unit move to a neighbour at the SAME
// distance d, then a shortest word (d + 1 moves; its stage-2' budget is one less)
static bool randomWord(St s, int d, int detour, mt19937_64& rng, Word& W) {
  u8 P[24];
  for (int i = 0; i < 24; i++) P[i] = i;
  int v = val(s), steps = 0;
  CHECK(v == d % 3, "class value %d, depth %d", v, d);
  if (detour) {
    int cand[63], n = 0;
    for (int m : UM)
      if (val(applyMove(m, s)) == v) cand[n++] = m;
    if (!n) return false;
    int m = cand[rng() % n];
    s = applyMove(m, s);
    for (int i = 0; i < 24; i++) P[i] = BMV[m].w[P[i]];
    W.mv[steps++] = m;
  }
  while (!isTarget(s)) {
    int w = (v + 2) % 3, cand[63], n = 0;
    for (int m : UM)
      if (val(applyMove(m, s)) == w) cand[n++] = m;
    if (!n || steps >= d + detour) return false;
    int m = cand[rng() % n];
    s = applyMove(m, s);
    for (int i = 0; i < 24; i++) P[i] = BMV[m].w[P[i]];
    W.mv[steps++] = m;
    v = w;
  }
  CHECK(steps == d + detour, "word of length %d from a depth-%d class (detour %d)", steps, d, detour);
  W.len = steps;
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
  int kind, d;  // kind: 0 pigeonhole, 1 search, 2 bad matching, 3 undecided, 4 no family for this budget
  double sec;
};
static int STALL = 3000;   // RC_STALL: stop sampling words after this many tries without a new one
static int ADAPT = 1;      // RC_ADAPT: 1 = also run the complete search at 64, 128, 256, ... new words (time limit RC_QSEC)
static double QSEC = 2.0;
static int FIRST = 64;      // RC_FIRST: the first adaptive search after this many new words (then doubling)
static vector<vector<u32>> MEM[2];  // members (wing-set masks) of F_{K-1} (index 0) and F_K (index 1), per column
static Result certify(u64 gi, int maxWords, double sec, const vector<u32>& B, int K) {
  double t0 = el();
  St x{};
  int p;
  decode(gi, x.a, x.a1, x.b, p);
  x.par = p;
  int d = depthOf(gi), budget = T - d;
  char buf[400];
  if (budget != K && budget != K - 1) {
    snprintf(buf, sizeof buf, "%llu d %d par %d NO FAMILY for budget %d", (unsigned long long)gi, d, p, budget);
    return {buf, {}, 4, d, el() - t0};
  }
  mt19937_64 rng(gi * 0x9E3779B97F4A7C15ull + 12345);
  vector<u64> U(WORDS, 0);
  set<pair<int, string>> seen;
  vector<Word> used;
  u64 covered = 0;
  int tries = 0, phase = 1, searches = 0;
  auto addWord = [&](const Word& W) {  // the family of budget T - (word length)
    u8 inv[24];
    for (int i = 0; i < 24; i++) inv[W.sigma[i]] = i;
    MT Tm = mkT(inv);
    int bw = T - W.len;
    CHECK(bw == K || bw == K - 1, "budget %d", bw);
    u64 added = 0;
    for (u32 m : MEM[bw == K][W.c]) {
      u32 q = rankSet(Tm(m));
      u64 bit = 1ull << (q & 63), &w = U[q >> 6];
      added += !(w & bit);
      w |= bit;
    }
    covered += added;
  };
  // returns 0 = no bad matching (complete), 1 = bad matching (in S), 2 = time limit
  Search S;
  auto search = [&](double lim) {
    S = Search();
    searches++;
    S.bm = U.data();
    S.p = p;
    for (int i = 0; i < 24; i++) S.ord[i] = i;
    S.deadline = el() + lim;
    S.all(B);
    return S.bad ? 1 : S.over ? 2 : 0;
  };
  auto certLine = [&](const char* how) {
    snprintf(buf, sizeof buf, "%llu d %d par %d CERT %s (phase %d): budget %d, %zu words (%d tries, %d searches), %llu wing sets outside U",
             (unsigned long long)gi, d, p, how, phase, budget, used.size(), tries, searches, (unsigned long long)(NWS - covered));
  };
  // phase 1: shortest words; phase 2 (only if needed and budget - 1 has a family): detour words of length d + 1
  for (; phase <= 2; phase++) {
    int detour = phase - 1;
    if (detour && budget - 1 != K - 1) break;
    int lastNew = tries, start = used.size(), next = FIRST;
    while ((int)used.size() - start < maxWords && tries - lastNew < STALL) {
      tries++;
      Word W;
      if (!randomWord(x, d, detour, rng, W)) {
        CHECK(detour, "descent failed for class %llu", (unsigned long long)gi);
        break;  // no neighbour at the same distance
      }
      if (!seen.insert({W.len * 64 + W.c, string((char*)W.sigma, 24)}).second) continue;
      lastNew = tries;
      used.push_back(W);
      addWord(W);
      if (NWS - covered < 2048) {
        certLine("pigeonhole");
        return {buf, used, 0, d, el() - t0};
      }
      if (ADAPT && (int)used.size() - start == next) {
        next *= 2;
        if (search(QSEC) == 0) {
          certLine("search (complete, no bad matching)");
          return {buf, used, 1, d, el() - t0};
        }
      }
    }
    int r = search(sec);
    if (r == 0) {
      certLine("search (complete, no bad matching)");
      return {buf, used, 1, d, el() - t0};
    }
    if (r == 2) {
      snprintf(buf, sizeof buf, "%llu d %d par %d UNDECIDED (time limit, phase %d): budget %d, %zu words (%d tries, %d searches), %llu outside U",
               (unsigned long long)gi, d, p, phase, budget, used.size(), tries, searches, (unsigned long long)(NWS - covered));
      return {buf, used, 3, d, el() - t0};
    }
    int n = snprintf(buf, sizeof buf, "%llu d %d par %d BAD MATCHING (phase %d): budget %d, %zu words (%d tries, %d searches), %llu outside U:",
                     (unsigned long long)gi, d, p, phase, budget, used.size(), tries, searches, (unsigned long long)(NWS - covered));
    for (int i = 0; i < 12; i++) n += snprintf(buf + n, sizeof buf - n, " %d-%d", S.badS[i], S.badT[i]);
  }
  return {buf, used, 2, d, el() - t0};
}
//---------------------------------------------------------------- main
int main(int ac, char** av) {
  CHECK(ac >= 6, "usage: rowcert_t SSTM|BTM <T> <list path> sample N [words] [seconds] [seed]");
  string metric = av[1], listPath = av[3], mode = av[4];
  const int TT = atoi(av[2]);
  CHECK(mode == "sample", "mode sample");
  long nSample = atol(av[5]);
  int maxWords = ac > 6 ? atoi(av[6]) : 3000;
  double sec = ac > 7 ? atof(av[7]) : 120;
  u64 seed = ac > 8 ? strtoull(av[8], 0, 10) : 2026;
  if (const char* e = getenv("RC_STALL")) STALL = atoi(e);
  if (const char* e = getenv("RC_ADAPT")) ADAPT = atoi(e);
  if (const char* e = getenv("RC_QSEC")) QSEC = atof(e);
  if (const char* e = getenv("RC_FIRST")) FIRST = atoi(e);
  setvbuf(stdout, 0, _IOLBF, 0);
  CHECK(metric == "SSTM" || metric == "BTM", "metric");
  const int met = metric == "SSTM" ? 0 : 2, K = 6;
  T = TT;      // stages 1+2 <= T
  L = TT - 7;  // the scan's candidates lie beyond the route p12, d <= T - 7 (depthOf reads d in L+1 .. L+3 off the mod-3 table)
  {
    string ms = to_string(met), ks = to_string(K);
    const char* fa[] = {"families", ms.c_str(), ks.c_str(), "24"};
    CHECK(families_main(4, (char**)fa) == 0, "families");
  }
  CHECK(MET == met, "families metric");
  for (int h = 0; h < 2; h++) {
    const vector<u64>& bm = h ? bmHi : bmLo;
    MEM[h].assign(48, {});
    for (int c = 0; c < 48; c++)
      for (size_t wi = 0; wi < WORDS; wi++)
        for (u64 z = bm[c * WORDS + wi]; z; z &= z - 1) MEM[h][c].push_back(U12[wi * 64 + __builtin_ctzll(z)]);
  }
  if (const char* e = getenv("M12_THREADS")) NT = atoi(e);
  for (int m = 0; m < NBM; m++)
    if (moveCost(BMV[m], met) == 1) UM.push_back(m);
  CHECK(UM.size() == (met == 2 ? 63u : 36u), "unit moves");
  for (int q = 0; q < 48; q++)
    if (SDET[q] == 1) ROT[NROT++] = q;
  for (int k = 0; k < NROT; k++) CHECK(permSign(SYM[ROT[k]].w, 24) == 0, "odd rotation");
  U3of7 = unrankList(7, 3);
  U7of15 = unrankList(15, 7);
  PMI.init();
  string low = metric;
  for (auto& ch : low) ch = tolower(ch);
  DIR = getenv("S1P_DIR") ? string(getenv("S1P_DIR")) : cubeData("stage1p_" + low);
  TAB.assign(PMI.rowRank.size() * (size_t)WPR, 0);
  {
    FILE* f = fopen((DIR + "/stage1p_" + metric + ".tab").c_str(), "rb");
    CHECK(f && fread(TAB.data(), 8, TAB.size(), f) == TAB.size(), "cannot read the table");
    fclose(f);
  }
  vector<u64> Uall = readU64(listPath);
  CHECK(!Uall.empty(), "%s is empty", listPath.c_str());
  vector<u64> rows;
  {
    mt19937_64 rng(seed);
    set<size_t> pick;
    while ((long)pick.size() < min<long>(nSample, Uall.size())) pick.insert(rng() % Uall.size());
    for (size_t i : pick) rows.push_back(Uall[i]);
  }
  map<int, long> byD;
  for (u64 g : Uall) byD[depthOf(g)]++;
  printf("\nrowcert_t %s: stages 1+2 <= %d, %zu uncovered classes (", metric.c_str(), T, Uall.size());
  for (auto& kv : byD) printf(" d=%d: %ld", kv.first, kv.second);
  printf(" ); sample of %zu (seed %llu), at most %d words per phase, stall %d tries, adaptive searches %d (first at %d words, limit %.1f s), final search limit %.0f s, %d threads  (%.0fs, %.2f GB)\n",
         rows.size(), (unsigned long long)seed, maxWords, STALL, ADAPT, FIRST, QSEC, sec, NT, el(), footprint() / 1e9);
  vector<u32> B = ballots();
  vector<Result> R(rows.size());
  atomic<int> done(0);
  double tStart = el();
  par(rows.size(), 1, [&](size_t a, size_t b, int) {
    for (size_t i = a; i < b; i++) {
      R[i] = certify(rows[i], maxWords, sec, B, K);
      int dn = ++done;
      if (dn % 20 == 0 || R[i].kind >= 2) printf("  [%d/%zu %.0fs] %s  (%.1fs)\n", dn, rows.size(), el(), R[i].line.c_str(), R[i].sec);
    }
  });
  double wall = el() - tStart;
  map<int, array<long, 5>> cnt;
  map<int, double> tsum, tmax;
  map<int, size_t> wsum, wmax;
  string out = listPath + ".certs_sample" + to_string(rows.size()) + "_seed" + to_string(seed) + ".txt";
  FILE* f = fopen(out.c_str(), "w");
  CHECK(f, "cannot write %s", out.c_str());
  for (auto& r : R) {
    cnt[r.d][r.kind]++;
    tsum[r.d] += r.sec;
    tmax[r.d] = max(tmax[r.d], r.sec);
    wsum[r.d] += r.used.size();
    wmax[r.d] = max(wmax[r.d], r.used.size());
    fprintf(f, "%s\n", r.line.c_str());
    if (r.kind <= 1)
      for (auto& W : r.used) {
        fprintf(f, "  word");
        for (int k = 0; k < W.len; k++) fprintf(f, " %d", W.mv[k]);  // budget T - length
        fprintf(f, "\n");
      }
  }
  fclose(f);
  long tot[5] = {};
  double ts = 0;
  for (auto& kv : cnt) {
    int d = kv.first;
    long n = 0;
    for (int k = 0; k < 5; k++) n += kv.second[k], tot[k] += kv.second[k];
    ts += tsum[d];
    printf("RESULT %s d=%d: %ld classes: %ld CERT pigeonhole, %ld CERT search, %ld BAD MATCHING, %ld UNDECIDED, %ld no family; time per "
           "class mean %.2f s max %.2f s; words mean %.0f max %zu\n", metric.c_str(), d, n, kv.second[0], kv.second[1], kv.second[2],
           kv.second[3], kv.second[4], tsum[d] / n, tmax[d], (double)wsum[d] / n, wmax[d]);
  }
  long n = rows.size();
  printf("RESULT %s: %ld sampled classes: %ld certified (%.1f%%), %ld bad, %ld undecided, %ld no family; mean %.2f thread-seconds per class; "
         "wall %.0f s on %d threads\n", metric.c_str(), n, tot[0] + tot[1], 100.0 * (tot[0] + tot[1]) / n, tot[2], tot[3], tot[4], ts / n, wall, NT);
  double proj = ts / n * Uall.size();
  printf("PROJECTION (estimate): %zu uncovered classes x %.2f thread-s = %.3g thread-hours = %.1f hours on %d threads\n", Uall.size(), ts / n,
         proj / 3600, proj / 3600 / NT, NT);
  printf("wrote %s  (%.0fs, %.2f GB)\n", out.c_str(), el(), footprint() / 1e9);
}
