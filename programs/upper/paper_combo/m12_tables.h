// m12_tables.h -- exact distance tables of three projections of the merged stage (all 63 moves, metric costs):
//   T1  stage 1:            (a, a1)            51,482,970 entries   goal: pair A on an axis in its 12-pattern orbit
//   TW  wing split:         (w, par)            5,408,312 entries   goal: w = q(LOW) for a rotation q, par = 0
//   PM  pairs onto axes:    (a, b, par) up to the 48 cube symmetries   goal: every pair on its own axis, par = 0
// Each is a lower bound for the merged distance, because the merged goal and moves project onto its goal and moves.
// They are kept in M12_DATA (default $TMPDIR/m12data) and built there when they are missing.
#pragma once
#include "m12_canon.h"

static string dataDir() {
  const char* t = getenv("M12_DATA");
  string d = t ? t : string(getenv("TMPDIR") ? getenv("TMPDIR") : "/tmp") + "/m12data";
  mkdir(d.c_str(), 0700);
  return d;
}
// the folder of the large data files: environment variable CUBE_DATA (see DATA.md)
static string cubeData(const string& sub) {
  const char* d = getenv("CUBE_DATA");
  CHECK(d && *d, "set CUBE_DATA to the folder for the large data files (see DATA.md)");
  return string(d) + "/" + sub;
}
static bool loadFile(const string& p, vector<u8>& v, size_t n) {
  FILE* f = fopen(p.c_str(), "rb");
  if (!f) return false;
  v.resize(n);
  bool ok = fread(v.data(), 1, n, f) == n;
  fclose(f);
  return ok;
}
static void saveFile(const string& p, const vector<u8>& v) {
  FILE* f = fopen((p + ".new").c_str(), "wb");
  CHECK(f && fwrite(v.data(), 1, v.size(), f) == v.size() && !fclose(f) && !rename((p + ".new").c_str(), p.c_str()), "cannot write %s", p.c_str());
}

// generic byte-table BFS with move costs 1 and 2; expand(i, cost, push) calls push(j) for every neighbour j of entry i
template<class E> static vector<double> byteBFS(vector<u8>& T, const vector<size_t>& goals, E expand, function<double(size_t)> weight = nullptr) {
  for (size_t g : goals) T[g] = 0;
  vector<double> lay;
  for (int d = 0;; d++) {
    atomic<u64> cnt(0);
    for (int c = 1; c <= 2; c++)
      par(T.size(), 1 << 16, [&](size_t a, size_t b, int) {
        u64 n = 0;
        for (size_t i = a; i < b; i++)
          if (T[i] == d) {
            n++;
            expand(i, c, [&](size_t j) {
              if (__atomic_load_n(&T[j], __ATOMIC_RELAXED) == 255) __atomic_store_n(&T[j], (u8)(d + c), __ATOMIC_RELAXED);
            });
          }
        if (c == 1) cnt += n;
      });
    if (!cnt) {
      bool more = false;
      for (size_t i = 0; i < T.size() && !more; i++) more = T[i] == d + 1;
      if (!more) break;
    }
    lay.push_back(cnt);
  }
  if (weight) {  // weighted layer sizes
    vector<vector<double>> w(NT, vector<double>(lay.size(), 0));
    par(T.size(), 1 << 16, [&](size_t a, size_t b, int t) {
      for (size_t i = a; i < b; i++)
        if (T[i] != 255) w[t][T[i]] += weight(i);
    });
    for (size_t d = 0; d < lay.size(); d++) {
      lay[d] = 0;
      for (int t = 0; t < NT; t++) lay[d] += w[t][d];
    }
  }
  return lay;
}

// ---------------------------------------------------------------- T1
static vector<u8> T1;
static inline size_t idx1(u32 a, u32 a1) { return (size_t)rankSet(a) * 70 + rankSet(pext24(a1, a)); }
static vector<double> buildT1(int met) {
  T1.assign(BINOM[24][8] * 70, 255);
  vector<size_t> g;
  for (int q = 0; q < 48; q++)
    if (SDET[q] == 1)
      for (u32 p : P12) g.push_back(idx1(SX[q](FBs), SX[q](p)));
  sort(g.begin(), g.end());
  g.erase(unique(g.begin(), g.end()), g.end());
  return byteBFS(T1, g, [&](size_t i, int c, auto push) {
    u32 a = U8[i / 70], a1 = pdep24(U4of8[i % 70], a);
    for (int m = 0; m < NBM; m++)
      if (moveCost(BMV[m], met) == c) push(idx1(MX[m](a), MX[m](a1)));
  });
}
// ---------------------------------------------------------------- TW
static vector<u8> TW;
static vector<double> buildTW(int met) {
  TW.assign(NW12 * 2, 255);
  vector<size_t> g;
  for (int q = 0; q < 48; q++)
    if (SDET[q] == 1) g.push_back((size_t)rankSet(SW[q](LOW)) * 2);
  sort(g.begin(), g.end());
  g.erase(unique(g.begin(), g.end()), g.end());
  return byteBFS(TW, g, [&](size_t i, int c, auto push) {
    u32 w = U12[i / 2];
    int p = i & 1;
    for (int m = 0; m < NBM; m++)
      if (moveCost(BMV[m], met) == c) push((size_t)rankSet(MW[m](w)) * 2 + (p ^ MSG[m]));
  });
}
// ---------------------------------------------------------------- PM
struct PMIndex {
  vector<u32> rc;       // canonical 8-set rank of every 8-set rank
  vector<u8> re;        // a cube symmetry taking it there
  vector<int> rowOf;    // canonical rank -> row id
  vector<u32> rowRank;  // row id -> canonical rank
  vector<vector<u8>> stab;
  static const u32 NCOL = 12870 * 2;
  void init() {
    size_t n = BINOM[24][8];
    rc.assign(n, 0);
    re.assign(n, 0);
    rowOf.assign(n, -1);
    par(n, 4096, [&](size_t a, size_t b, int) {
      for (size_t r = a; r < b; r++) {
        u32 best = ~0u;
        int e = 0;
        for (int g = 0; g < 48; g++) {
          u32 q = rankSet(SX[g](U8[r]));
          if (q < best) {
            best = q;
            e = g;
          }
        }
        rc[r] = best;
        re[r] = e;
      }
    });
    for (u32 r = 0; r < n; r++)
      if (rc[r] == r) {
        rowOf[r] = rowRank.size();
        rowRank.push_back(r);
        vector<u8> s;
        for (int g = 0; g < 48; g++)
          if (SX[g](U8[r]) == U8[r]) s.push_back(g);
        stab.push_back(s);
      }
  }
  size_t size() const { return rowRank.size() * (size_t)NCOL; }
  inline size_t index(u32 a, u32 b, int p, int* st = nullptr) const {
    u32 r = rankSet(a), cr = rc[r];
    int row = rowOf[cr];
    u32 A = U8[cr], B = SX[re[r]](b), cA = ALL ^ A;
    const vector<u8>& S = stab[row];
    u32 best = rankSet(pext24(B, cA));
    int n = 1;
    for (size_t k = 1; k < S.size(); k++) {  // S[0] is the identity
      u32 q = rankSet(pext24(SX[S[k]](B), cA));
      if (q < best) {
        best = q;
        n = 1;
      } else if (q == best)
        n++;
    }
    if (st) *st = n;
    return (size_t)row * NCOL + best * 2 + p;
  }
  inline void state(size_t i, u32& a, u32& b, int& p) const {
    size_t row = i / NCOL, col = i % NCOL;
    a = U8[rowRank[row]];
    b = pdep24(U8of16[col / 2], ALL ^ a);
    p = col & 1;
  }
};
static PMIndex PMI;
static vector<u8> PM;
static vector<double> buildPM(int met) {
  PM.assign(PMI.size(), 255);
  vector<size_t> g;
  u32 ax[3] = {FBs, UDs, RLs};
  for (int x = 0; x < 3; x++)
    for (int y = 0; y < 3; y++)
      if (x != y) g.push_back(PMI.index(ax[x], ax[y], 0));
  sort(g.begin(), g.end());
  g.erase(unique(g.begin(), g.end()), g.end());
  return byteBFS(
      PM, g,
      [&](size_t i, int c, auto push) {
        u32 a, b;
        int p;
        PMI.state(i, a, b, p);
        for (int m = 0; m < NBM; m++)
          if (moveCost(BMV[m], met) == c) push(PMI.index(MX[m](a), MX[m](b), p ^ MSG[m]));
      },
      [&](size_t i) {
        u32 a, b;
        int p, st;
        PMI.state(i, a, b, p);
        size_t j = PMI.index(a, b, p, &st);
        return j == i ? 48.0 / st : 0.0;  // orbit size; non-canonical entries are never reached
      });
}
static inline int hPM(const St& s) { return PM[PMI.index(s.a, s.b, s.par)]; }
static inline int h1(const St& s) { return T1[idx1(s.a, s.a1)]; }
static inline int hW(const St& s) { return TW[(size_t)rankSet(s.w) * 2 + s.par]; }

static void loadOrBuild(int met, bool pm, bool verbose) {
  string d = dataDir(), M = metricName(met);
  auto run = [&](const char* nm, vector<u8>& T, size_t n, function<vector<double>()> b) {
    string p = d + "/" + nm + "_" + M + ".bin";
    if (loadFile(p, T, n)) return;
    auto lay = b();
    if (verbose) {
      printf("%s %s:", nm, M.c_str());
      double s = 0;
      for (double x : lay) {
        printf(" %.0f", x);
        s += x;
      }
      printf("  | total %.0f, max %zu  (%.0fs)\n", s, lay.size() - 1, el());
    }
    saveFile(p, T);
  };
  run("T1", T1, BINOM[24][8] * 70, [&] { return buildT1(met); });
  run("TW", TW, NW12 * 2, [&] { return buildTW(met); });
  if (pm) {
    if (PMI.rowRank.empty()) PMI.init();
    run("PM", PM, PMI.size(), [&] { return buildPM(met); });
  }
}
