// families.cpp -- the stage-2 "cut families" of Byun's preprint (sec. 2.1), computed exactly in the merged stage 1+2 coordinates of
// m12_common.h, and a search for "bad matchings" in them (with a time limit).  "The preprint" below is Byun's.
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/families" families.cpp
//   M12_MEMCAP=1500000000 M12_THREADS=6 nice -n 10 "$TMPDIR/families" <metric 0 SSTM | 1 OBTM | 2 BTM> <k> <hash bits> [seconds per column] [1|2|3]
//   (last argument: search F_{k-1}, F_k or both; default both)
//
// SETTING.  Merged state (a, a1, b, w, par) of m12_common.h.  The preprint's stage 1 ends with every centre pair on an axis and the
// special pair's pattern in its 12-pattern orbit ("centre target"); its stage 2 then moves the wings with ALL moves (centres may leave
// and come back) until stage 3 can start.  For a centre-target column q = (a = F/B, a1 in P12, b in {U/D, R/L}, par) the family is
//     F_k(q) = { wing sets w : the merged state (q, w) is within k moves of the stage-3 entry set G' },
// G' = the goal set of the merged stages 1+2 (72 states) together with its image under complementing w (the legal relabelling that swaps all 12 pairs),
// i.e. "centres in target, low wings on LOW or on HIGH, even wing permutation".  The preprint's "cuts" are wing sets up to complement, so
// its 155,174-cut family corresponds to 310,348 of our wing sets.
//
// METHOD (exact).  Breadth-first search from G' on classes under 192 symmetries (canonical keys of m12_canon.h; one pass for the moves of cost 1 and
// one for cost 2), storing the ball of radius k-2.  Layer k-1 is generated on the fly (children not in the stored ball), and layer k
// (cost-1 children of layer k-1, cost-2 children of layer k-2) is only tested for the centre target.  Every centre-target state found is turned to a = F/B and marked in all 64 of its
// images under the symmetries that keep the F/B axis.  Bitmaps: 12 patterns x 2 b x 2 par x 2,704,156 wing sets, for depth k-1 and k.
//
// BAD MATCHINGS.  A real centre-complete position is a column q plus a perfect matching M of the 24 wing positions (the 12 edge pairs).
// Its 2,048 legal labellings are the transversals S of M with sgn(M, S) = par.  Budget k suffices for every
// position of column q iff no matching has all of its legal transversals outside F_k(q) ("B_k = empty" in the preprint).  The search is
// the branch and bound of ../merge12/coverz.cpp on this bitmap; every bad matching it reports is re-checked by counting its 2,048
// transversals.  A search that ends before its time limit is complete, and then "none" is a proof; a search that the limit stops
// (printed as such) proves nothing.  A found matching proves that the family fails.
#include "m12_canon.h"
#include <mutex>

static int MET;
static u32 AXM[3];  // centre spots of the x (R/L), y (U/D), z (F/B) axes
static vector<u32> P12X[3];
static inline int axisOf(u32 m) { return m == AXM[2] ? 2 : m == AXM[1] ? 1 : m == AXM[0] ? 0 : -1; }
static inline bool inSlice(const St& s) {
  int x = axisOf(s.a);
  if (x < 0) return false;
  int y = axisOf(s.b);
  if (y < 0 || y == x) return false;
  const auto& P = P12X[x];
  for (u32 p : P)
    if (p == s.a1) return true;
  return false;
}
static const size_t NWS = 2704156, WORDS = NWS / 64 + 1;
static int colOf(u32 a1, u32 b, int par) {
  int i = find(P12.begin(), P12.end(), a1) - P12.begin();
  CHECK(i < 12 && (b == UDs || b == RLs), "column");
  return (i * 2 + (b == RLs)) * 2 + par;
}
static vector<u64> bmLo, bmHi;  // depth <= k-1, depth <= k: 48 columns x WORDS
static vector<Sym> toFB[3], stabFB;
static void mark(vector<u64>& bm, const St& s) {
  St t = applySym(toFB[axisOf(s.a)][0], s);
  for (auto& y : stabFB) {
    St u = applySym(y, t);
    size_t c = colOf(u.a1, u.b, u.par), r = rankSet(u.w);
    __atomic_fetch_or(&bm[c * WORDS + (r >> 6)], 1ull << (r & 63), __ATOMIC_RELAXED);
  }
}
static inline bool bit(const vector<u64>& bm, int c, u32 r) { return bm[c * WORDS + (r >> 6)] >> (r & 63) & 1; }

//------------------------------------------------------------------------------------------ bad-matching search (as in ../merge12/coverz.cpp)
static vector<int> LOWS;
static int sgnp(const u8* p) {
  bool v[24] = {};
  int s = 0;
  for (int i = 0; i < 24; i++) {
    int l = 0, j = i;
    while (!v[j]) v[j] = 1, j = p[j], l++;
    if (l) s ^= (l - 1) & 1;
  }
  return s;
}
static int signMS(const u8* s, const u8* t) {
  u8 p[24];
  for (int k = 0; k < 12; k++) p[LOWS[k]] = s[k], p[PARTNER[LOWS[k]]] = t[k];
  return sgnp(p);
}
struct Search {
  const u64* bm;
  int p = 0;
  u64 nodes = 0, looks = 0;
  bool bad = false, over = false;
  u8 badS[12], badT[12];
  double deadline = 1e18;
  int ord[24];
  u32 S0;
  int cas;
  u32 sb[12], tb[12];
  u8 sp[12], tp[12];
  u32 E[2048], O[2048];
  int nE, nO, asg[12];
  bool reached(u32 s) const { u32 i = rankSet(s); return bm[i >> 6] >> (i & 63) & 1; }
  int legalReached(const u8* s, const u8* t) const {
    u32 s0 = 0;
    int n = 0, tot = 0;
    for (int i = 0; i < 12; i++) s0 |= 1u << s[i];
    int par = signMS(s, t) ^ p;
    for (u32 k = 0; k < 4096; k++)
      if ((__builtin_popcount(k) & 1) == par) {
        u32 x = s0;
        for (int i = 0; i < 12; i++)
          if (k >> i & 1) x ^= 1u << s[i] | 1u << t[i];
        tot++;
        n += reached(x);
      }
    CHECK(tot == 2048, "labellings");
    return n;
  }
  bool dfs(u32 unS, u32 unT, const u16* cand) {
    if (!(++nodes & 0xfff) && el() > deadline) { over = true; return true; }
    if (!unS) {
      u8 s[12], t[12];
      for (int i = 0; i < 12; i++) s[i] = sp[i], t[i] = tp[asg[i]];
      if (signMS(s, t) != (p ^ cas)) return false;
      memcpy(badS, s, 12);
      memcpy(badT, t, 12);
      bad = true;
      CHECK(!legalReached(s, t), "reported matching is not bad");
      return true;
    }
    int best = -1, bn = 99;
    for (u32 v = unS; v; v &= v - 1) {
      int i = __builtin_ctz(v), n = __builtin_popcount(cand[i]);
      if (n < bn) bn = n, best = i;
    }
    const int e0 = nE, o0 = nO;
    for (u32 v = cand[best]; v; v &= v - 1) {
      int q = __builtin_ctz(v);
      u32 w = sb[best] | tb[q];
      asg[best] = q;
      for (int k = 0; k < o0; k++) E[e0 + k] = O[k] ^ w;
      for (int k = 0; k < e0; k++) O[o0 + k] = E[k] ^ w;
      nE = e0 + o0;
      nO = o0 + e0;
      const u32* L = cas ? E + e0 : O + o0;
      int nL = cas ? o0 : e0;
      u16 c2[12];
      u32 uS = unS & ~(1u << best), uT = unT & ~(1u << q), any = 0;
      bool ok = true;
      for (u32 x = uS; x && ok; x &= x - 1) {
        int i = __builtin_ctz(x);
        u32 c = cand[i] & uT, keep = 0;
        for (u32 y = c; y; y &= y - 1) {
          int r = __builtin_ctz(y);
          u32 b = S0 ^ sb[i] ^ tb[r];
          bool hit = false;
          for (int k = 0; k < nL; k++) {
            looks++;
            if (reached(b ^ L[k])) { hit = true; break; }
          }
          if (!hit) keep |= 1u << r;
        }
        c2[i] = keep;
        any |= keep;
        ok = keep;
      }
      if (ok && (uT & ~any)) ok = false;
      if (ok && dfs(uS, uT, c2)) return true;
      nE = e0;
      nO = o0;
    }
    return false;
  }
  void root(u32 x, int c) {
    u32 s = 0;
    int a = 0, b = 0, sr[12], tr[12];
    for (int i = 0; i < 24; i++)
      if (x >> i & 1) { s |= 1u << ord[i]; sr[a] = i; sp[a] = ord[i]; sb[a++] = 1u << ord[i]; }
      else { tr[b] = i; tp[b] = ord[i]; tb[b++] = 1u << ord[i]; }
    if (!c && reached(s)) return;
    S0 = s;
    cas = c;
    u16 cand[12];
    for (int i = 0; i < 12; i++) {
      u32 m = 0;
      for (int j = 0; j < 12; j++)
        if (tr[j] > sr[i] && !(c && (looks++, reached(s ^ sb[i] ^ tb[j])))) m |= 1u << j;
      if (!m) return;
      cand[i] = m;
    }
    E[0] = 0;
    nE = 1;
    nO = 0;
    dfs(4095, 4095, cand);
  }
  void all(const vector<u32>& B) {
    for (int c = 0; c < 2 && !bad && !over; c++)
      for (u32 x : B) {
        root(x, c);
        if (bad || over) break;
      }
  }
};
static vector<u32> ballots() {
  vector<u32> v;
  function<void(int, int, u32)> f = [&](int i, int o, u32 s) {
    int c = i - o;
    if (i == 24) { v.push_back(s); return; }
    if (o < 12) f(i + 1, o + 1, s | 1u << i);
    if (c < o) f(i + 1, o, s);
  };
  f(0, 0, 0);
  CHECK(v.size() == 208012, "Catalan number");
  return v;
}

int main(int ac, char** av) {
  CHECK(ac >= 4, "usage: families metric k hashbits [seconds per column]");
  MET = atoi(av[1]);
  int K = atoi(av[2]), bits = atoi(av[3]);
  double SEC = ac > 4 ? atof(av[4]) : 0;
  if (const char* e = getenv("M12_THREADS")) NT = atoi(e);
  setvbuf(stdout, 0, _IOLBF, 0);
  startWatchdog();
  initGeometry();
  initUnrank();
  Canon C;
  C.init();
  AXM[0] = RLs, AXM[1] = UDs, AXM[2] = FBs;
  for (int x = 0; x < 3; x++) {
    set<u32> s;
    for (int q = 0; q < 48; q++)
      if (SDET[q] == 1 && SX[q](FBs) == AXM[x])
        for (u32 p : P12) s.insert(SX[q](p));
    P12X[x].assign(s.begin(), s.end());
    CHECK(P12X[x].size() == 12, "P12 on axis %d has %zu patterns", x, P12X[x].size());
  }
  for (auto& y : C.Y) {
    bool plain = !y.ac && !y.bc && !y.lc;
    for (int x = 0; x < 3; x++)
      if (plain && SX[y.g](AXM[x]) == FBs) toFB[x].push_back(y);
    if (SX[y.g](FBs) == FBs) stabFB.push_back(y);
  }
  CHECK(stabFB.size() == 64 && !toFB[0].empty() && !toFB[1].empty() && !toFB[2].empty(), "symmetries");
  LOWS.clear();
  for (int i = 0; i < 24; i++)
    if (LOW >> i & 1) LOWS.push_back(i);
  vector<int> mv[3];
  for (int m = 0; m < NBM; m++) mv[moveCost(BMV[m], MET)].push_back(m);
  // goal set G' = G u complement(G)
  vector<St> G = goalSet();
  size_t nG = G.size();
  for (size_t i = 0; i < nG; i++) { St t = G[i]; t.w ^= ALL; G.push_back(t); }
  set<St> GS(G.begin(), G.end());
  printf("%s, k = %d: goal set G' has %zu states (merge12's %zu and their complements); 192 symmetries  (%.1fs)\n", metricName(MET), K, GS.size(), nG, el());
  bmLo.assign(48 * WORDS, 0);
  bmHi.assign(48 * WORDS, 0);
  HashSet H(bits);
  vector<vector<u64>> F(K + 2);
  for (auto& g : GS) {
    u64 k = C.key(g);
    if (H.add(k, 0)) F[0].push_back(k);
  }
  // Layers 0..K-2 are stored (classes in H and in F).  Layer K-1 is generated on the fly: a cost-1 child of layer K-2 or a cost-2 child
  // of layer K-3 that is not in the stored ball is exactly at distance K-1.  Layer K = cost-1 children of layer K-1 and cost-2 children of
  // layer K-2; only their centre-target members are used (marked, never stored).  Marking is idempotent, so repeats do no harm.
  CHECK(K >= 2, "k >= 2");
  u64 tot = 0;
  for (int d = 0; d <= K - 2; d++) {
    atomic<u64> nsl(0);
    par(F[d].size(), 1024, [&](size_t a, size_t b, int) {
      for (size_t i = a; i < b; i++) {
        St s = unkey(F[d][i]);
        if (inSlice(s)) { mark(bmLo, s); mark(bmHi, s); nsl++; }
      }
    });
    tot += F[d].size();
    printf("  layer %d: %zu classes (%llu with centres in target)   [%.0fs, %.2f GB, hash load %.2f]\n", d, F[d].size(), (u64)nsl, el(),
           footprint() / 1e9, (double)tot / H.slots);
    CHECK(tot < 0.8 * H.slots, "hash set too full");
    for (int c = 1; c <= 2; c++) {
      int e = d + c;
      if (mv[c].empty() || e > K) continue;
      vector<vector<u64>> nx(NT);
      atomic<u64> fly(0), hitLo(0), hitHi(0);
      par(F[d].size(), 64, [&](size_t a, size_t b, int t) {
        for (size_t i = a; i < b; i++) {
          St s = unkey(F[d][i]);
          for (int m : mv[c]) {
            St u = applyMove(m, s);
            if (e <= K - 2) {
              u64 k = C.key(u);
              if (H.add(k, e)) nx[t].push_back(k);
            } else if (e == K) {
              if (inSlice(u)) { mark(bmHi, u); hitHi++; }
            } else {  // e == K-1
              if (H.get(C.key(u)) != 255) continue;
              fly++;
              if (inSlice(u)) { mark(bmLo, u); mark(bmHi, u); hitLo++; }
              for (int m2 : mv[1]) {
                St v = applyMove(m2, u);
                if (inSlice(v)) { mark(bmHi, v); hitHi++; }
              }
            }
          }
        }
      });
      for (auto& v : nx) F[e].insert(F[e].end(), v.begin(), v.end());
      if (e == K - 1)
        printf("  layer %d (on the fly, from layer %d by cost-%d moves): %llu states visited, %llu with centres in target; %llu of their cost-1 children (layer <= %d) with centres in target   [%.0fs]\n",
               e, d, c, (u64)fly, (u64)hitLo, (u64)hitHi, K, el());
      if (e == K) printf("  layer %d (not stored, from layer %d by cost-%d moves): %llu children with centres in target   [%.0fs]\n", K, d, c, (u64)hitHi, el());
    }
    vector<u64>().swap(F[d]);  // layer d is fully expanded
  }
  // statistics per column
  auto stats = [&](const vector<u64>& bm, int depth) {
    printf("\nFamily F_%d (wing sets per column; a cut = a wing set up to complement):\n", depth);
    u64 mn = ~0ull, mx = 0;
    for (int c = 0; c < 48; c++) {
      u64 n = 0;
      for (size_t w = 0; w < WORDS; w++) n += __builtin_popcountll(bm[c * WORDS + w]);
      mn = min(mn, n);
      mx = max(mx, n);
      // closed under complement?
      for (u32 r = 0; r < NWS; r += 997) {
        u32 cr = rankSet(ALL ^ U12[r]);
        CHECK(bit(bm, c, r) == bit(bm, c, cr), "family not closed under complement");
      }
    }
    printf("  per column: min %llu, max %llu wing sets  (%.3f%% - %.3f%% of 2,704,156)\n", mn, mx, 100.0 * mn / NWS, 100.0 * mx / NWS);
    for (int p = 0; p < 2; p++) {
      u64 a = ~0ull, b = 0;
      for (int c = p; c < 48; c += 2) {
        u64 n = 0;
        for (size_t w = 0; w < WORDS; w++) n += __builtin_popcountll(bm[c * WORDS + w]);
        a = min(a, n), b = max(b, n);
      }
      printf("  par = %d columns: min %llu, max %llu wing sets (%.3f%% - %.3f%%)\n", p, a, b, 100.0 * a / NWS, 100.0 * b / NWS);
    }
    for (int b = 0; b < 2; b++)
      for (int p = 0; p < 2; p++) {
        u64 inter = 0, uni = 0;
        for (size_t w = 0; w < WORDS; w++) {
          u64 I = ~0ull, U = 0;
          for (int i = 0; i < 12; i++) { I &= bm[((i * 2 + b) * 2 + p) * WORDS + w]; U |= bm[((i * 2 + b) * 2 + p) * WORDS + w]; }
          inter += __builtin_popcountll(I);
          uni += __builtin_popcountll(U);
        }
        printf("  b = %s, par = %d: intersection over the 12 patterns %llu wing sets = %llu cuts; union %llu\n", b ? "R/L" : "U/D", p, inter, inter / 2, uni);
      }
    for (int p = 0; p < 2; p++) {
      u64 all = 0;
      for (size_t w = 0; w < WORDS; w++) {
        u64 I = ~0ull;
        for (int c = p; c < 48; c += 2) I &= bm[c * WORDS + w];
        all += __builtin_popcountll(I);
      }
      printf("  par = %d: intersection over its 24 columns (12 patterns x 2 b) %llu wing sets = %llu cuts\n", p, all, all / 2);
    }
    printf("  fewest unreached wing sets in a column: %llu (the pigeonhole test needs < 2,048)\n", NWS - mx);
  };
  stats(bmLo, K - 1);
  stats(bmHi, K);
  printf("(%.0fs, %.2f GB)\n", el(), footprint() / 1e9);
  if (SEC <= 0) return 0;
  // time-limited bad-matching search, both depths, all 48 columns
  vector<u32> B = ballots();
  int passes = ac > 5 ? atoi(av[5]) : 3;  // 1 = search F_{k-1}, 2 = search F_k, 3 = both
  for (int pass = 0; pass < 2; pass++) {
    if (!(passes >> pass & 1)) continue;
    const vector<u64>& bm = pass ? bmHi : bmLo;
    int depth = pass ? K : K - 1;
    mutex mu;
    int nbad = 0, nover = 0, nclear = 0;
    vector<string> ex;
    vector<int> todo;  // columns with identical bitmaps (a pattern and its complement) are searched once
    {
      set<vector<u64>> seen;
      for (int c = 0; c < 48; c++)
        if (seen.insert(vector<u64>(bm.begin() + c * WORDS, bm.begin() + (c + 1) * WORDS)).second) todo.push_back(c);
    }
    printf("\nB_%d search: %zu distinct columns of 48\n", depth, todo.size());
    par(todo.size(), 1, [&](size_t a, size_t b, int) {
      for (size_t z = a; z < b; z++) {
        size_t c = todo[z];
        Search S;
        double t0 = el();
        S.bm = &bm[c * WORDS];
        S.p = c & 1;
        for (int i = 0; i < 24; i++) S.ord[i] = i;
        S.deadline = el() + SEC;
        S.all(B);
        lock_guard<mutex> g(mu);
        if (!S.bad) {
          char buf[200];
          snprintf(buf, 200, "column pattern %zu b %s par %zu: %s after %.1f s, %llu nodes", c / 4, (c / 2) & 1 ? "R/L" : "U/D", c & 1,
                   S.over ? "UNDECIDED (time limit)" : "no bad matching (complete search)", el() - t0, S.nodes);
          ex.push_back(buf);
        }
        if (S.bad) {
          nbad++;
          if (nbad <= 3) {
            char buf[256];
            int n = snprintf(buf, 256, "column pattern %zu b %s par %zu: bad matching", c / 4, (c / 2) & 1 ? "R/L" : "U/D", c & 1);
            for (int i = 0; i < 12; i++) n += snprintf(buf + n, 256 - n, " %d-%d", S.badS[i], S.badT[i]);
            ex.push_back(buf);
          }
        } else if (S.over) nover++;
        else nclear++;
      }
    });
    printf("B_%d search (%.0f s per column): %d columns with a bad matching, %d with none (search complete), %d undecided (time limit)\n", depth, SEC,
           nbad, nclear, nover);
    for (auto& s : ex) printf("  %s\n", s.c_str());
    // the paper's stronger claim: one COMMON family (the intersection over all even-parity columns) already meets every matching
    {
      vector<u64> I(WORDS, ~0ull);
      for (int c = 0; c < 48; c += 2)
        for (size_t w = 0; w < WORDS; w++) I[w] &= bm[c * WORDS + w];
      Search S;
      double t0 = el();
      S.bm = I.data();
      S.p = 0;
      for (int i = 0; i < 24; i++) S.ord[i] = i;
      S.deadline = el() + SEC;
      S.all(B);
      printf("  common even-parity family (intersection of the 24 even columns): %s after %.1f s\n",
             S.bad ? "BAD MATCHING" : S.over ? "UNDECIDED (time limit)" : "no bad matching (complete search)", el() - t0);
    }
  }
  printf("(%.0fs, %.2f GB)\n", el(), footprint() / 1e9);
}
