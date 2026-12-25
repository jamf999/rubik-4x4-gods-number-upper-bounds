// anneal_bad.cpp -- looks for bad positions of bad12.cpp in two other ways and checks that every one it finds is in the list.
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/anneal_bad" anneal_bad.cpp
//   S2_DIR=<folder of R_BTM_ext47_8.bin> S2_THREADS=2 nice -n 10 "$TMPDIR/anneal_bad" LIST CASES SECONDS [K N]
//     LIST = output of bad12; CASES = lines that start with "n  C B Q p" (LIST itself will do: a case is taken once); SECONDS = time for the
//     annealing of each case; K N: only the cases i (from 0) with i % N == K
//
// The energy of a wing pairing is the number of its 2,048 legal labellings that some ending of stage 1 puts within 8 moves; a bad pairing has
// energy 0.  Nothing of bad12.cpp is used: the labellings within 8 are read from the table of stage2z by the lookup functions of ../merge12/s12x.cpp,
// one at a time, and the endings are found here by trying all block turns and all turns of the cube.
//   1. Neighbours: take a pairing of the list (at most 400 random ones), choose any 4 of its 12 pairs and give their 8 wings any other partners:
//      495 x 105 pairings.  All with energy 0 must be in the list.
//   2. Simulated annealing from random pairings; a step gives the wings of two pairs other partners.  All with energy 0 must be in the list.
#define main s12x_main
#include "../merge12/s12x.cpp"
#undef main

typedef array<u8, 24> Pairing;              // a pair is places 2i, 2i + 1 of the array
static Pairing matesOf(const Pairing& r) {  // the partner of every place: the same for all ways to write the pairing
  Pairing m;
  for (int i = 0; i < 24; i++) m[r[i]] = r[i ^ 1];
  return m;
}
struct Position {
  int n, p;
  u32 C, B, Q;
};
struct End {
  MT w;
  u32 q;
  int p;
};
static vector<Position> readCases(const char* fn, map<int, set<Pairing>>* list) {
  vector<Position> v;
  set<int> seen;
  FILE* f = fopen(fn, "r");
  CHECK(f, "cannot open %s", fn);
  char line[8192];
  while (fgets(line, sizeof line, f)) {
    Position x;
    int at = 0;
    CHECK(sscanf(line, "%d %u %u %u %d%n", &x.n, &x.C, &x.B, &x.Q, &x.p, &at) == 5, "line of %s", fn);
    if (seen.insert(x.n).second) v.push_back(x);
    if (!list) continue;
    Pairing r;
    char *a = line + at, *b;
    for (u8& y : r) {
      y = strtol(a, &b, 10);
      CHECK(a != b && y < 24, "pairing");
      a = b;
    }
    (*list)[x.n].insert(matesOf(r));
  }
  fclose(f);
  return v;
}
int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  CHECK(ac == 4 || ac == 6, "usage: anneal_bad LIST CASES SECONDS [K N]");
  startWatchdog();
  Model M(2, EXT47);
  Cols C(M);
  Table t(M, getenv("S2_DIR") ? getenv("S2_DIR") : ".", 8);
  Look L{M, C, t};
  map<int, set<Pairing>> list;
  readCases(av[1], &list);
  const vector<Position> cases = readCases(av[2], nullptr);
  const size_t PK = ac == 6 ? atoi(av[4]) : 0, PN = ac == 6 ? atoi(av[5]) : 1;
  bool good = true;
  for (size_t z = PK; z < cases.size(); z += PN) {
    const Position& K = cases[z];
    vector<End> ends;
    set<alt::Perm> seen;  // two adjacent layers turned one way = the other two turned the other way, up to a turn of the cube
    for (int m = 0; m < NBM; m++)
      for (int s = 0; s < 48; s++) {
        const SY& r = SYM[s];
        if (r.det != 1) continue;
        const alt::Perm mv = alt::ofMove(m);
        const u32 q = alt::img(r.x, alt::img(mv.x, K.Q)), b = alt::img(r.x, alt::img(mv.x, K.B)), c = alt::img(r.x, alt::img(mv.x, K.C));
        if (q != FBs || !count(M.pat12.begin(), M.pat12.end(), b)) continue;
        if (!seen.insert(alt::after(alt::ofSym(s), mv)).second) continue;
        u8 w[24];
        for (int i = 0; i < 24; i++) w[i] = r.w[mv.w[i]];
        ends.push_back({mk(w), (u32)(M.cidx(c) * C.nf + C.pos[M.fidx(b)]), K.p ^ alt::odd(w, 24)});
      }
    CHECK(ends.size() == 48, "6 endings in 8 orientations each");
    vector<u8> in(1 << 24, 0);  // labelling S is within 8 for some ending
    par(M.sets.size(), [&](size_t a, size_t b, int) {
      for (size_t i = a; i < b; i++) {
        const u32 S = M.sets[i];
        bool x = false;
        for (auto& e : ends) x = x || L.R(e.w(S), e.q, e.p);
        in[S] = x;
      }
    });
    auto energy = [&](const Pairing& r) {
      u8 s[12], t[12];
      u32 S = 0, w[12];
      for (int i = 0; i < 12; i++) {
        s[i] = r[2 * i];
        t[i] = r[2 * i + 1];
        S |= 1u << s[i];
        w[i] = 1u << s[i] | 1u << t[i];
      }
      if (signMS(s, t) != K.p) S ^= w[0];
      int n = in[S];
      for (u32 x = 1; x < 2048; x++) {  // Gray code on pairs 1..11, pair 0 keeps the number of exchanges even
        S ^= w[__builtin_ctz(x) + 1] ^ w[0];
        n += in[S];
      }
      return n;
    };
    const set<Pairing>& have = list[K.n];
    set<Pairing> near, found;
    mutex mu;
    atomic<u64> looked(0);
    vector<Pairing> from;
    for (auto& x : have) {
      Pairing r;
      int n = 0;
      for (int i = 0; i < 24; i++)
        if (i < x[i]) {
          r[n++] = i;
          r[n++] = x[i];
        }
      from.push_back(r);
    }
    mt19937 g0(5);
    shuffle(from.begin(), from.end(), g0);
    if (from.size() > 400) from.resize(400);
    if (!from.empty())
      par(
          from.size(),
          [&](size_t a, size_t b, int) {
            for (size_t i = a; i < b; i++) {
              CHECK(energy(from[i]) == 0, "a pairing of the list is not bad");
              for (u32 m = 0; m < 4096; m++) {
                if (__builtin_popcount(m) != 4) continue;
                Pairing r = from[i];
                int at[8], n = 0;  // the 8 places of the array that get new contents
                u8 w[8];
                for (int j = 0; j < 12; j++)
                  if (m >> j & 1)
                    for (int h = 0; h < 2; h++) {
                      at[n] = 2 * j + h;
                      w[n++] = r[2 * j + h];
                    }
                function<void(u32, int)> go = [&](u32 used, int done) {  // the first wing without a partner gets every other one
                  if (done == 8) {
                    looked++;
                    if (energy(r)) return;
                    lock_guard<mutex> l(mu);
                    near.insert(matesOf(r));
                    return;
                  }
                  const int x = __builtin_ctz(~used);
                  for (int y = x + 1; y < 8; y++) {
                    if (used >> y & 1) continue;
                    r[at[done]] = w[x];
                    r[at[done + 1]] = w[y];
                    go(used | 1u << x | 1u << y, done + 2);
                  }
                };
                go(0, 0);
              }
            }
          },
          1);
    atomic<u64> runs(0), hits(0);
    const double end = el() + atof(av[3]);
    par(
        T,
        [&](size_t a, size_t, int) {
          mt19937 rng(1000 * K.n + a);
          while (el() < end) {
            Pairing r;
            for (int i = 0; i < 24; i++) r[i] = i;
            shuffle(r.begin(), r.end(), rng);
            int e = energy(r);
            const int N = 12000;
            for (int i = 0; i < N && e; i++) {
              const double temp = 2.5 * pow(0.3, (double)i / N);
              const int x = rng() % 24, y = rng() % 24;
              if (x / 2 == y / 2) continue;
              swap(r[x], r[y]);
              const int e2 = energy(r);
              if (e2 <= e || (rng() >> 8) * 0x1p-24 < exp((e - e2) / temp)) e = e2;
              else swap(r[x], r[y]);
            }
            runs++;
            if (e) continue;
            hits++;
            lock_guard<mutex> l(mu);
            found.insert(matesOf(r));
          }
        },
        1);
    size_t missing = 0, missing2 = 0;
    for (auto& x : near) missing += !have.count(x);
    for (auto& x : found) missing2 += !have.count(x);
    good &= !missing && !missing2;
    printf("case %d, %zu bad pairings in the list.  Neighbours of %zu of them: %llu looked at, %zu different bad ones, %zu not in the "
           "list.  Annealing: %llu runs,\n"
           "  %llu ended at a bad pairing, %zu different ones, %zu not in the list  [%.0fs]\n",
           K.n, have.size(), from.size(), (u64)looked, near.size(), missing, (u64)runs, (u64)hits, found.size(), missing2, el());
  }
  printf("%s\n", good ? "RESULT: every bad pairing found is in the list" : "FAILED: the list is not complete");
  return !good;
}
