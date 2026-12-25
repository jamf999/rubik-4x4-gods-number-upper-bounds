// cert.cpp -- the family lemma, and a checker for the certificates of the classes that no route covers.
//   cert lemma                        F_7 has a legal set for every pairing at every start configuration of merged stage 3 (p = 0): so "p12 within 9" gives
//                                     stages 1+2 within 16.  Controls that must fail: 6 moves; and 7 moves from configurations with p = 1.
//   cert check MAP OUT FILE...        every certificate of the files: only the class number and the words are read.  OUT: "class-key good|bad ..." lines
//   cert match OUT UNCOVERED          is every class of UNCOVERED (scan.cpp) among the good ones of OUT?  Both are compared by a canonical form.
//   cert make LIST OUT WORDS MAX      own certificates for classes "a a1 b p": at most MAX shortest words to the goals of route p12 (and as many that are one
//                                     move longer, if a class at distance 10 needs them).  WORDS: "C a a1 b p number-of-words" lines, then "  word" lines
//                                     with three digits per move: axis, layer 0..3, quarter turns
//   cert own OUT WORDS                decides the certificates of such a file; nothing else is read
//
// What a certificate proves.  A class fixes c = (spots of P, of its first colour, of a second pair; wing parity p).  A position of the class has some
// pairing M of the wing places; its legal sets S are those with sgn(M,S) = p.  Let w be a word that takes c to a start configuration c' of merged
// stage 3, and S a set with w(S) in F_(16-|w|)(c').  Then w and at most 16-|w| more moves take the position, with S called low, to a start of merged
// stage 3.  A legal set stays legal under moves (both sides of sgn(M,S) = p change by the parity of the move), and it is even at the end as p = 0 there.
// R = union over w of w^-1 F_(16-|w|)(w c).  If every pairing has a legal set in R, every position of the class needs at most 16 moves in stages 1+2.
// Nothing depends on the colours inside the pairs b and c.
#include "certs.h"
#include "raw.h"
struct Verdict { bool good = false, over = false; u64 n = 0, nodes = 0; double t = 0; };
static vector<Verdict> decide(const vector<Cert>& v, FILE* o, u64 limit) {
  vector<Verdict> r(v.size());
  vector<SetBits> R(nThreads(), SetBits(SBW));
  vector<std::unique_ptr<PairSearch>> ps;
  for (int t = 0; t < nThreads(); t++) ps.emplace_back(new PairSearch);
  std::mutex mu;
  double next = secs() + 30, work = 0;
  size_t done = 0, good = 0;
  parallel(v.size(), 1, [&](size_t i, int t) {
    const double a = secs();
    reachOf(v[i], R[t]);
    Verdict& x = r[i];
    x.n = toUnreached(R[t]);
    x.good = ps[t]->run(R[t].data(), v[i].c.p, limit), x.over = ps[t]->over;
    for (u64 k : ps[t]->nodes) x.nodes += k;
    x.t = secs() - a;
    std::lock_guard<std::mutex> g(mu);
    if (o) {
      fprintf(o, "%llu %u %u %u %d %s %llu %zu %llu %.3f", canon(v[i].c), v[i].c.a, v[i].c.a1, v[i].c.b, v[i].c.p, x.good ? "good" : x.over ? "limit" : "bad", v[i].gi, v[i].w.size(), x.n, x.t);
      if (ps[t]->found) for (int k = 0; k < 12; k++) fprintf(o, " %d-%d", ps[t]->X[k], ps[t]->Y[k]);
      fprintf(o, "\n");
    }
    done++, good += x.good, work += x.t;
    if (secs() > next) next = secs() + 30, printf("  %zu of %zu: good %zu; %.2f thread-s per class; %.0f s\n", done, v.size(), good, work / done, secs());
  });
  return r;
}
static void summary(const vector<Cert>& v, const vector<Verdict>& r) {
  u64 g = 0, b = 0, ov = 0, words = 0, nodes = 0, mn = ~0ull, mx = 0;
  double t = 0, tm = 0;
  std::map<size_t, u64> len;
  std::set<u64> keys;
  for (size_t i = 0; i < v.size(); i++) {
    (r[i].good ? g : r[i].over ? ov : b)++, words += v[i].w.size(), nodes += r[i].nodes, mn = std::min(mn, r[i].n), mx = std::max(mx, r[i].n), t += r[i].t, tm = std::max(tm, r[i].t);
    for (auto& w : v[i].w) len[w.size()]++;
    if (r[i].good) keys.insert(canon(v[i].c));
  }
  printf("words by length:");
  for (auto& x : len) printf(" %zu: %llu", x.first, x.second);
  printf("\nCERTIFICATES: %zu, words %llu; every pairing has a legal set: %llu; bad pairing: %llu; undecided: %llu; different classes certified: %zu\n", v.size(), words, g, b, ov, keys.size());
  printf("sets in R %llu .. %llu; %.3e search nodes, %.0f thread-s, longest class %.1f s; %.1f s, peak %.2f GB\n", mn, mx, (double)nodes, t, tm, secs(), gPeak / 1e9);
}

// ---------------------------------------------------------------------------------------------- own certificates
struct Maker {  // words of exactly D moves (turns about one axis in increasing layer order) from c to a start configuration of merged stage 3, through a
  const RawBall& B;  // configuration at distance exactly 5 from the starts; if D is the distance of c these are all shortest words
  int D;
  size_t maxWords;
  vector<vector<u8>> out;
  u8 path[32];
  void down(u64 k, int at, int left, int ax, int lay) {
    if (out.size() >= maxWords) return;
    if (!left) { out.emplace_back(path, path + at); return; }
    for (int u = 0; u < 36; u++) { if (MV[u].ax == ax && MV[u].lay <= lay) continue; const u64 m = mvKey(k, u); if (B.dist(m) == left - 1) path[at] = u, down(m, at + 1, left - 1, MV[u].ax, MV[u].lay); }
  }
  void go(u64 k, int at, int ax, int lay) {
    if (out.size() >= maxWords) return;
    if (at == D - 5) { if (B.dist(k) == 5) down(k, at, 5, ax, lay); return; }
    for (int u = 0; u < 36; u++) { if (MV[u].ax == ax && MV[u].lay <= lay) continue; path[at] = u, go(mvKey(k, u), at + 1, MV[u].ax, MV[u].lay); }
  }
};

int main(int ac, char** av) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  memoryCap(4.0);
  REQ(ac >= 2, "usage: see the head of cert.cpp");
  const string mode = av[1];
  buildFam();
  printf("states within 0..3 moves of the 144 starts, new at each distance: %llu %llu %llu %llu; %zu centre configurations; %d threads\n", famLayer[0], famLayer[1], famLayer[2], famLayer[3], ballOf.size(), nThreads());
  checkSymmetric();
  if (mode == "lemma") {
    const vector<Conf> st = start3Confs();
    // p = the wing parity of the start; its legal labellings are those with sgn = p.  Controls: 6 moves; and starts with odd p (F_7 of the odd configuration)
    struct Row { int n, p; bool want; };
    for (const Row& r : {Row{7, 0, true}, Row{6, 0, false}, Row{7, 1, false}}) {
      std::mutex mu;
      int good = 0, bad = 0;
      std::map<u64, int> sizes;
      vector<std::unique_ptr<PairSearch>> ps;
      for (int t = 0; t < nThreads(); t++) ps.emplace_back(new PairSearch);
      parallel(st.size(), 1, [&](size_t i, int t) {
        SetBits R(SBW, 0);
        Conf c = st[i];
        c.p = r.p;
        const u64 words = family(c, r.n, R), n = toUnreached(R);
        const bool ok = ps[t]->run(R.data(), r.p);
        std::lock_guard<std::mutex> g(mu);
        (ok ? good : bad)++, sizes[n]++;
        if (i == 0) printf("  (%llu words of at most %d moves)\n", words, r.n - 3);
      });
      printf("F_%d, wing parity %d: every pairing has a legal set at %d of the 72 configurations, some pairing has none at %d;  sizes (configurations):", r.n, r.p, good, bad);
      for (auto& x : sizes) printf(" %llu (%d)", x.first, x.second);
      printf("   %.0f s\n", secs());
      if (r.want) REQ(bad == 0, "THE FAMILY LEMMA FAILS"); else REQ(bad > 0, "a control does not fail");
    }
    printf("LEMMA HOLDS: from every start configuration with p = 0, at most 7 moves give a legal start of merged stage 3; both controls fail as they must   peak %.2f GB\n", gPeak / 1e9);
    return 0;
  }
  if (mode == "check") {
    REQ(ac >= 5, "cert check MAP OUT FILE...");
    readMap(av[2]);
    fillFamilies(5, 6);
    vector<Cert> v = readCerts(vector<string>(av + 4, av + ac));
    if (getenv("T51_EVERY")) { const size_t k = atol(getenv("T51_EVERY")); vector<Cert> s; for (size_t i = k / 2; i < v.size(); i += k) s.push_back(v[i]); v.swap(s); printf("ONLY EVERY %zu-th CERTIFICATE\n", k); }
    FILE* o = fopen(av[3], "w");
    REQ(o, "cannot write");
    const vector<Verdict> r = decide(v, o, 0);
    fclose(o);
    summary(v, r);
    return 0;
  }
  if (mode == "match") {
    REQ(ac == 4, "cert match OUT UNCOVERED");
    std::set<u64> ok, un;
    FILE* f = fopen(av[2], "r");
    REQ(f, "OUT");
    static char l[4096];
    while (fgets(l, sizeof l, f)) { u64 k; Conf c; char w[16]; REQ(sscanf(l, "%llu %u %u %u %d %15s", &k, &c.a, &c.a1, &c.b, &c.p, w) == 6 && canon(c) == k, "OUT line"); if (!strcmp(w, "good")) ok.insert(k); }
    fclose(f);
    f = fopen(av[3], "r");
    REQ(f, "UNCOVERED");
    size_t n = 0, miss = 0;
    u64 raw = 0;
    while (fgets(l, sizeof l, f)) {
      Conf c;
      REQ(sscanf(l, "%u %u %u %d", &c.a, &c.a1, &c.b, &c.p) == 4, "UNCOVERED line");
      const u64 k = canon(c);
      REQ(un.insert(k).second, "a class is listed twice");
      std::set<u64> orb;
      for (int g = 0; g < 48; g++) for (int e = 0; e < 4; e++) { Conf d{SX[g](c.a), SX[g](c.a1), SX[g](c.b), c.p}; if (e & 1) d.a1 ^= d.a; if (e & 2) d.b = FULL24 ^ d.a ^ d.b; orb.insert(confKey(d)); }
      n++, raw += orb.size();
      if (!ok.count(k)) { if (miss++ < 5) printf("  not certified: %s", l); }
    }
    fclose(f);
    size_t extra = 0;
    for (u64 k : ok) extra += !un.count(k);
    printf("uncovered classes: %zu (%llu raw states); certified: %zu; UNCOVERED AND NOT CERTIFIED: %zu; certified but not in the list: %zu\n", n, raw, ok.size(), miss, extra);
    printf(miss ? "MATCH FAILS\n" : "MATCH COMPLETE: every uncovered class has a good certificate\n");
    return miss ? 3 : 0;
  }
  if (mode == "own") {
    REQ(ac == 4, "cert own OUT WORDS");
    fillFamilies(5, 6);
    const vector<Cert> v = readOwn(av[3]);
    FILE* o = fopen(av[2], "w");
    REQ(o, "cannot write");
    const vector<Verdict> r = decide(v, o, 0);
    fclose(o);
    summary(v, r);
    return 0;
  }
  REQ(mode == "make" && ac == 6, "mode");
  buildKeys();
  fillFamilies(5, 6);
  vector<Cert> v;
  FILE* f = fopen(av[2], "r");
  REQ(f, "LIST");
  { Cert c; while (fscanf(f, "%u %u %u %d", &c.c.a, &c.c.a1, &c.c.b, &c.c.p) == 4) c.gi = 0, v.push_back(c); }
  fclose(f);
  RawBall B;
  { vector<u64> g; for (const Conf& c : start3Confs()) g.push_back(confKey(c)); B.build(g, 5); }
  const size_t maxW = atol(av[5]);
  vector<int> dist(v.size(), 0);
  auto words = [&](size_t i, int D) { Maker m{B, D, maxW, {}, {}}; m.go(confKey(v[i].c), 0, -1, -1); v[i].w.insert(v[i].w.end(), m.out.begin(), m.out.end()); };
  parallel(v.size(), 1, [&](size_t i, int) {
    REQ(B.dist(confKey(v[i].c)) < 0, "distance below 6");
    for (int D = 6; v[i].w.empty(); D++) REQ(D <= 11, "distance above 11"), words(i, D), dist[i] = D;
  });
  std::map<int, int> ds;
  for (int d : dist) ds[d]++;
  for (auto& x : ds) printf("distance %d to the goals of route p12: %d classes\n", x.first, x.second);
  printf("shortest words made: %.0f s\n", secs());
  FILE* o = fopen(av[3], "w");
  REQ(o, "cannot write");
  vector<Verdict> r = decide(v, nullptr, 0);
  size_t more = 0;
  parallel(v.size(), 1, [&](size_t i, int) { if (!r[i].good && dist[i] == 10) words(i, 11); });  // also words that are one move longer than needed
  for (size_t i = 0; i < v.size(); i++) more += !r[i].good && dist[i] == 10;
  if (more) printf("%zu classes at distance 10 get words of 11 moves as well: %.0f s\n", more, secs());
  r = decide(v, o, 0);
  fclose(o);
  o = fopen(av[4], "w");
  REQ(o, "cannot write");
  for (const Cert& c : v) {
    fprintf(o, "C %u %u %u %d %zu\n", c.c.a, c.c.a1, c.c.b, c.c.p, c.w.size());
    for (const auto& w : c.w) { fprintf(o, "  word"); for (int u : w) fprintf(o, " %d%d%d", MV[u].ax, MV[u].lay, MV[u].t); fprintf(o, "\n"); }
  }
  fclose(o);
  summary(v, r);
}
