// solve.cpp -- complete solutions of real positions along the routes of the claim: stages 1+2 within 16, merged stage 3 within 15, 3x3x3 within 20.
//   solve MAP Z9LIST CACHE OUT NR NZ NC SEED OWNWORDS CERTFILE...
// Positions:
//   R (NR) uniformly random.  First a pair with p12 within 9; if there is none, a pair with zg9 within 7; if there is none, a certificate.
//   Z (NZ) random centres for which p12 fails for all three pairs and the best pair needs exactly 7 moves to a depth-9 column; the wings are made hard:
//          at the end column of the word found, a pairing with few legal sets within 9 moves is looked for by steps that improve it.
//   C (NC) classes with a certificate, half of them those with the smallest R; the wings are made hard in the same way against R.
//   E      one position, with wings made hard, of every class of OWNWORDS (cert make: the classes that only routes given up here would cover)
// OUT: "kind route n12 n3 n333 a a1 b p | colours of the 96 stickers | moves (axis layer quarter-turns)".  replay.py checks OUT without any of this code.
#include "certs.h"
#include "climb.h"
#include "cube3.h"
#include "raw.h"
#include "stage3.h"
#include "st1.h"

static vector<u8> b5dist;                       // distance of every entry of the ball of cols.h
static size_t b5find(u32 q, u32 S) { const auto b = b5set.begin() + b5at[q], e = b5set.begin() + b5at[q + 1]; const auto i = std::lower_bound(b, e, S); return i != e && *i == S ? i - b5set.begin() : ~(size_t)0; }
static u32 mvCol(u32 q, int k) { return colId(mvC[k][q / (2 * NFS)], mvF[k][q / 2 % NFS], (q & 1) ^ MV[M28[k]].wodd); }
static void buildDist() {
  b5dist.assign(b5set.size(), 255);
  vector<u32> colAt(b5set.size());
  for (u32 q = 0; q < NCOL; q++) for (u32 i = b5at[q]; i < b5at[q + 1]; i++) { colAt[i] = q; if (goalCol(q) && (b5set[i] == LOW || b5set[i] == HIGH)) b5dist[i] = 0; }
  for (int d = 0; d < 5; d++) parallel(b5set.size() / 4096 + 1, 8, [&](size_t blk, int) {
    for (size_t i = blk * 4096; i < std::min(b5set.size(), (blk + 1) * 4096); i++) if (__atomic_load_n(&b5dist[i], __ATOMIC_RELAXED) == d) for (int k = 0; k < 28; k++) { const size_t j = b5find(mvCol(colAt[i], k), MW[M28[k]](b5set[i])); REQ(j != ~(size_t)0, "ball"); u8 un = 255; __atomic_compare_exchange_n(&b5dist[j], &un, (u8)(d + 1), false, __ATOMIC_RELAXED, __ATOMIC_RELAXED); }
  });
  u64 n[6] = {0};
  for (u8 d : b5dist) REQ(d <= 5, "distance"), n[d]++;
  for (int d = 0; d <= 5; d++) REQ(n[d] == ballLayer[d], "layers of the ball");
}
// Stage 2 from a position with the special pair on z: a word of at most D of the 28 moves to S = LOW or HIGH with S legal.
static bool stage2(const Pos& Q, u32 q0, int D, vector<int>& out) {
  const Legal ok(Q);
  int path[12];
  std::function<bool(u32, int, int, int, int)> go = [&](u32 q, int at, int L, int ax, int lay) -> bool {
    if (at == L) {
      for (u32 i = b5at[q]; i < b5at[q + 1]; i++) {
        if (L && b5dist[i] < 5) continue;            // shorter ones were seen with a smaller L
        u32 S = b5set[i];
        for (int k = at - 1; k >= 0; k--) S = MWinv[path[k]](S);
        if (!ok(S)) continue;
        out.assign(path, path + at);
        size_t e = i;
        u32 c = q;
        while (b5dist[e]) { bool dn = false; for (int k = 0; k < 28 && !dn; k++) { const u32 c2 = mvCol(c, k); const size_t j = b5find(c2, MW[M28[k]](b5set[e])); if (j != ~(size_t)0 && b5dist[j] + 1 == b5dist[e]) out.push_back(M28[k]), c = c2, e = j, dn = true; } REQ(dn, "no way down"); }
        return true;
      }
      return false;
    }
    for (int k = 0; k < 28; k++) { const Mv& m = MV[M28[k]]; if (m.ax == ax && m.lay <= lay) continue; path[at] = M28[k]; if (go(mvCol(q, k), at + 1, L, m.ax, m.lay)) return true; }
    return false;
  };
  for (int L = 0; L + 5 <= D; L++) if (go(q0, 0, L, -1, -1)) return true;
  return false;
}
static bool isStart3(const Conf& c, u32 S) { if (!start3Conf(c)) return false; const u32 l = LOWax[axisOf(c.a)]; return S == l || S == (FULL24 ^ l); }
static bool toStart3(const Conf& c, u32 S, int left, vector<int>& out) {
  if (isStart3(c, S)) return true;
  if (!left) return false;
  for (int u = 0; u < 36; u++) { out.push_back(u); if (toStart3(moveConf(c, u), MW[u](S), left - 1, out)) return true; out.pop_back(); }
  return false;
}
// a word of at most n unit moves from P (pair k special) to a start of merged stage 3 with a legal S
static bool familyWord(const Pos& P, const Conf& c0, int n, vector<int>& out) {
  const Legal ok(P);
  int path[12];
  std::function<bool(const Conf&, int, int, int, int)> go = [&](const Conf& c, int at, int L, int ax, int lay) -> bool {
    if (at == L) {
      const auto it = ballOf.find(confKey(c));
      if (it == ballOf.end()) return false;
      for (u32 i = it->second.from; i < it->second.to; i++) {
        u32 S = ballSets[i];
        for (int k = at - 1; k >= 0; k--) S = MWinv[path[k]](S);
        if (!ok(S)) continue;
        out.assign(path, path + at);
        for (int l = 0; l <= 3; l++) { vector<int> e; if (toStart3(c, ballSets[i], l, e)) { out.insert(out.end(), e.begin(), e.end()); return true; } }
        fail("ball entry without a word");
      }
      return false;
    }
    for (int u = 0; u < 36; u++) { if (MV[u].ax == ax && MV[u].lay <= lay) continue; path[at] = u; if (go(moveConf(c, u), at + 1, L, MV[u].ax, MV[u].lay)) return true; }
    return false;
  };
  for (int L = 0; L + 3 <= n; L++) if (go(c0, 0, L, -1, -1)) return true;
  return false;
}
// ---------------------------------------------------------------------------------------------- hard wings
static void wingsOf(const Pairing& m, int p, std::mt19937_64& r, u8* w) {  // a wing permutation with this pairing and parity p
  int o[12];
  for (int i = 0; i < 12; i++) o[i] = i;
  std::shuffle(o, o + 12, r);
  for (int j = 0; j < 12; j++) { const int k = o[j]; const bool e = r() & 1; w[j] = e ? m.y[k] : m.x[k], w[j + 12] = e ? m.x[k] : m.y[k]; }
  if (permParity(w, 24) != p) std::swap(w[0], w[12]);
}
// centres with P = pair 0 on c.a (colour 0 on c.a1), pair 1 on c.b; colours inside pairs 1 and 2 random
static void centresOf(const Conf& c, std::mt19937_64& r, u8* x) {
  vector<int> v[4];
  for (int i = 0; i < 24; i++) v[c.a1 >> i & 1 ? 0 : c.a >> i & 1 ? 1 : c.b >> i & 1 ? 2 : 3].push_back(i);
  for (auto& q : v) std::shuffle(q.begin(), q.end(), r);
  int n = 0;
  for (auto& q : v) for (int i : q) x[n++] = i;
}

int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  memoryCap(5.0);
  REQ(ac >= 11, "usage: see the head of solve.cpp");
  const int NR = atoi(av[5]), NZ = atoi(av[6]), NC = atoi(av[7]);
  const u64 seed = strtoull(av[8], 0, 10);
  buildCols(), buildKeys(), buildFam(), buildPos(), c3::buildCube3(), buildStage3(av[3]), buildBall5(), buildDist();
  readMap(av[1]);
  fillFamilies(5, 6);
  vector<Cert> certs = readCerts(vector<string>(av + 10, av + ac));
  const size_t nTheirs = certs.size();
  for (const Cert& c : readOwn(av[9])) certs.push_back(c);
  std::unordered_map<u64, int> certAt;
  for (size_t i = 0; i < certs.size(); i++) certAt[canon(certs[i].c)] = i;
  RawBall P12, Z9;
  {
    vector<u64> g;
    for (const Conf& c : start3Confs()) g.push_back(confKey(c));
    P12.build(g, 5);
    g.clear();
    const Goals z = goalsList(av[2]);
    for (int X = 0; X < 3; X++) for (u32 q = 0; q < NCOL; q++) if (z.col[q]) { const SetMap& h = SX[symInv[toZ[X]]]; g.push_back(confKey({h(axisMask(2)), h(colF(q)), h(colC(q)), (int)(q & 1)})); }
    Z9.build(g, getenv("T51_Z9BALL") ? atoi(getenv("T51_Z9BALL")) : 2);   // 1 only for tests with little memory
  }
  printf("ready: %.0f s, %.2f GB\n", secs(), footprintBytes() / 1e9);

  struct Job { char kind; int cert; };
  vector<Job> jobs;
  {
    std::mt19937_64 r(seed);
    vector<int> all(nTheirs);
    for (size_t i = 0; i < all.size(); i++) all[i] = i;
    std::shuffle(all.begin(), all.end(), r);
    if (NC) {
      vector<u32> n(certs.size());
      vector<SetBits> R(nThreads(), SetBits(SBW));
      const size_t look = std::min<size_t>(nTheirs, 4000);   // R of 4000 random certificates; the smallest of them are used
      parallel(look, 4, [&](size_t i, int t) { reachOf(certs[all[i]], R[t]); n[all[i]] = sbCount(R[t]); });
      vector<int> few(all.begin(), all.begin() + look);
      std::sort(few.begin(), few.end(), [&](int a, int b) { return n[a] < n[b]; });
      for (int i = 0; i < NC / 2 && i < (int)look; i++) jobs.push_back({'C', few[i]});
      for (int i = 0; i < NC - NC / 2; i++) jobs.push_back({'C', all[(look + i) % all.size()]});
      printf("certificates with the smallest R among %zu random ones: %u .. %u sets   %.0f s\n", look, n[few[0]], n[few[std::max(0, NC / 2 - 1)]], secs());
    }
    for (size_t i = nTheirs; i < certs.size(); i++) jobs.push_back({'E', (int)i});
    for (int i = 0; i < NR; i++) jobs.push_back({'R', -1});
    for (int i = 0; i < NZ; i++) jobs.push_back({'Z', -1});
  }
  FILE* o = fopen(av[4], "w");
  REQ(o, "cannot write");
  std::mutex mu;
  std::map<string, std::array<std::map<int, int>, 4>> hist;
  std::map<char, std::map<int, int>> leasts;
  size_t done = 0;
  double next = secs() + 30;
  Pos I;
  for (int i = 0; i < 96; i++) I.s[i] = i;
  parallel(jobs.size(), 1, [&](size_t ji, int) {
    std::mt19937_64 r(seed * 1000003 + ji);
    const Job& J = jobs[ji];
    static thread_local SetBits R(SBW);
    u8 w[24], k[8], x[24];
    int t[8], least = -1;
    randomCorners(r, k, t);
    vector<u8> w1;                               // stage 1' word
    Pos P;
    string route;
    int pair = -1;
    vector<int> w12;
    if (J.kind == 'C' || J.kind == 'E') {
      const Cert& ct = certs[J.cert];
      reachOf(ct, R);
      wingsOf(hardPairing(R, ct.c.p, r, 6, least), ct.c.p, r, w), centresOf(ct.c, r, x);
      P = build(w, k, t, x);
    } else if (J.kind == 'R') {
      for (int i = 0; i < 24; i++) w[i] = x[i] = i;
      std::shuffle(w, w + 24, r), std::shuffle(x, x + 24, r);
      if (permParity(x, 24) != permParity(k, 8)) std::swap(x[0], x[1]);   // same colour: parity of corners and centres agree in real positions
      P = build(w, k, t, x);
    } else {
      while (true) {
        for (int i = 0; i < 24; i++) w[i] = x[i] = i;
        std::shuffle(w, w + 24, r), std::shuffle(x, x + 24, r);
        P = build(w, k, t, x);
        bool p12 = false;
        for (int q = 0; q < 3 && !p12; q++) p12 = P12.exact(confKey(confOf(P, q)), 9, w1) >= 0;
        if (p12) continue;
        int best = 99;
        for (int q = 0; q < 3 && best > 6; q++) { const int d = Z9.exact(confKey(confOf(P, q)), 7, w1); if (d >= 0 && d < best) best = d, pair = q; }
        if (best == 7) break;
      }
      REQ(Z9.exact(confKey(confOf(P, pair)), 7, w1) == 7, "zg9");
      Conf c = confOf(P, pair);
      Pos Q = P;
      for (u8 u : w1) c = moveConf(c, u), turn(Q, u);
      const u32 q = columnOf(c.a, c.a1, c.b, c.p);
      Puller pl;
      pl.reach(q, 9, R);                          // sets as seen after the turn to z
      u8 w2[24], w3[24], back[24];
      wingsOf(hardPairing(R, q & 1, r, 3, least), q & 1, r, w2);
      const int gz = symInv[toZ[axisOf(c.a)]];
      for (int i = 0; i < 24; i++) back[i] = SG[gz].w[i];
      for (size_t i = w1.size(); i-- > 0;) for (int j = 0; j < 24; j++) back[j] = MV[moveInv[w1[i]]].w[back[j]];
      for (int h = 0; h < 24; h++) w3[h] = back[w2[h]];
      const u64 before = confKey(confOf(P, pair));
      P = build(w3, k, t, x);
      REQ(confKey(confOf(P, pair)) == before, "the hard wings change the class");
      Pos T = P;                                  // the word must lead to the column with the wings that were chosen there
      for (u8 u : w1) turn(T, u);
      T = rotated(T, toZ[axisOf(c.a)]);
      for (int h = 0; h < 24; h++) REQ(wingAt(T, h) == w2[h], "the hard wings are not at the column");
    }
    const Pos P0 = P;
    // ---- stages 1+2
    if (J.kind == 'R') {
      for (int q = 0; q < 3 && route.empty(); q++) if (P12.exact(confKey(confOf(P, q)), 9, w1) >= 0) route = "p12", pair = q;
      for (int q = 0; q < 3 && route.empty(); q++) if (Z9.exact(confKey(confOf(P, q)), 7, w1) >= 0) route = "zg9", pair = q;
    } else if (J.kind == 'Z') route = "zg9";
    if (route.empty()) {
      route = "cert";
      for (int q = 0; q < 3 && pair < 0; q++) if (certAt.count(canon(confOf(P, q)))) pair = q;
      REQ(pair >= 0, "A POSITION WITHOUT ROUTE: %u %u %u %d", confOf(P, 0).a, confOf(P, 0).a1, confOf(P, 0).b, confOf(P, 0).p);
      const Conf c = confOf(P, pair);
      const Cert& ct = certs[certAt.at(canon(c))];
      int g = -1;
      for (int h = 0; h < 48 && g < 0; h++) { const u32 a = SX[h](c.a), a1 = SX[h](c.a1), b = SX[h](c.b); if (a == ct.c.a && (a1 == ct.c.a1 || a1 == (a ^ ct.c.a1)) && (b == ct.c.b || b == (FULL24 ^ a ^ ct.c.b))) g = h; }
      REQ(g >= 0 && c.p == ct.c.p, "symmetry to the certified class");
      bool ok = false;
      for (const auto& cw : ct.w) {
        Pos Q = P;
        Conf d = c;
        vector<int> a, e;
        for (u8 u : cw) { const int v = CONJ[symInv[g]][u]; a.push_back(v), turn(Q, v), d = moveConf(d, v); }
        REQ(start3Conf(d), "the word of the certificate does not end on the axes");
        if (!familyWord(Q, d, 16 - (int)cw.size(), e)) continue;
        w12 = a, w12.insert(w12.end(), e.begin(), e.end()), ok = true;
        break;
      }
      REQ(ok, "THE CERTIFICATE OF CLASS %llu FAILS FOR A POSITION", ct.gi);
    } else {
      Pos Q = P;
      Conf c = confOf(P, pair);
      for (u8 u : w1) turn(Q, u), c = moveConf(c, u), w12.push_back(u);
      vector<int> e;
      if (route == "p12") { REQ(familyWord(Q, c, 7, e), "THE FAMILY LEMMA FAILS FOR A POSITION"); }
      else {
        const int g = toZ[axisOf(c.a)];
        vector<int> z;
        REQ(stage2(rotated(Q, g), columnOf(c.a, c.a1, c.b, c.p), 9, z), "A DEPTH-9 COLUMN FAILS FOR A POSITION");
        for (int v : z) e.push_back(CONJ[symInv[g]][v]);
      }
      w12.insert(w12.end(), e.begin(), e.end());
    }
    REQ(w12.size() <= 16, "stages 1+2 take %zu moves", w12.size());
    for (int u : w12) turn(P, u);
    // ---- merged stage 3
    const Conf c = confOf(P, pair);
    REQ(start3Conf(c), "stages 1+2 do not end in a start of merged stage 3");
    const int g = toZ[axisOf(c.a)];
    vector<int> w3, w333;
    for (int v : solveStage3(rotated(P, g), 15)) w3.push_back(CONJ[symInv[g]][v]);
    for (int u : w3) turn(P, u);
    // ---- 3x3x3
    int fr = -1;
    for (int h = 0; h < 48; h++) if (SG[h].det == 1) { bool ok = true; for (int d = 0; d < 6; d++) ok &= colourMask(P, d) == 15u << (4 * linD(SG[h].L, d)); if (ok) fr = h; }
    REQ(fr >= 0, "after merged stage 3 the centres are not a solved scheme");
    for (int v : c3::solve(rotated(P, symInv[fr]), 20)) w333.push_back(CONJ[fr][v]);
    for (int u : w333) turn(P, u);
    REQ(isSolved(P) && w3.size() <= 15 && w333.size() <= 20 && w12.size() + w3.size() + w333.size() <= 51, "not solved within 51");
    std::lock_guard<std::mutex> l(mu);
    const Conf s = confOf(P0, pair);
    fprintf(o, "%c %s %zu %zu %zu %u %u %u %d |", J.kind, route.c_str(), w12.size(), w3.size(), w333.size(), s.a, s.a1, s.b, s.p);
    int col[96];
    for (int i = 0; i < 96; i++) col[P0.s[i]] = STK[i].d;
    fprintf(o, " ");
    for (int v : col) fprintf(o, "%d", v);
    fprintf(o, " |");
    for (auto* v : {&w12, &w3, &w333}) for (int u : *v) fprintf(o, " %d%d%d", MV[u].ax, MV[u].lay, MV[u].t);
    fprintf(o, "\n");
    auto& hh = hist[string(1, J.kind) + " " + route];
    hh[0][w12.size()]++, hh[1][w3.size()]++, hh[2][w333.size()]++, hh[3][w12.size() + w3.size() + w333.size()]++;
    if (least >= 0) leasts[J.kind][least]++;
    done++;
    if (secs() > next) next = secs() + 30, printf("  %zu of %zu positions solved; %.0f s, %.2f GB\n", done, jobs.size(), secs(), footprintBytes() / 1e9);
  });
  fclose(o);
  for (auto& e : hist) {
    int n = 0;
    for (auto& z : e.second[0]) n += z.second;
    printf("%s: %d positions solved.", e.first.c_str(), n);
    const char* nm[4] = {"stages 1+2", "stage 3", "3x3x3", "total"};
    for (int j = 0; j < 4; j++) { printf("  %s:", nm[j]); for (auto& z : e.second[j]) printf(" %d (%d)", z.first, z.second); }
    printf("\n");
  }
  for (auto& e : leasts) { printf("kind %c: legal sets of the hard pairing in R (positions):", e.first); for (auto& z : e.second) printf(" %d (%d)", z.first, z.second); printf("\n"); }
  printf("SOLVE DONE: %zu positions, all within 51 moves   %.0f s, peak %.2f GB\n", done, secs(), gPeak / 1e9);
}
