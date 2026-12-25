// verify33.cpp -- checks of the finished search ../merged_stage3_btmc.cpp and the test of the last-move trick, from the shards res13.* (all states
// farther than 13 moves; written with MS3_KEEP=1).
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/verify33" verify33.cpp
//   nice -n 10 "$TMPDIR/verify33" DIR tail            every state of res13 has a neighbour outside, so the maximum depth is 14
//   nice -n 10 "$TMPDIR/verify33" DIR halfturns       how many states of res13 are joined to another one by an F/B block half turn
//   nice -n 10 "$TMPDIR/verify33" DIR pick N SEED OUT  claims for "dist33 check": N random states, N/4 random members, N/4 of rows with symmetries
//   nice -n 10 "$TMPDIR/verify33" DIR member FILE     for lines "pi(12) column ..": is the state in res13?
//   nice -n 10 "$TMPDIR/verify33" DIR cert CERT [BAD]  checks every line of the output of rescue.cpp for all 39,200 variants, by playing the moves
//        forwards on the pieces; no code of rescue.cpp, no stage 2 tables.  BAD = output of bad12: CERT must have the same positions in the same
//        order.
//
// From the solver only the scalar geometry (moves, symmetries, row numbers, column numbers) is used, none of the vector code, the load tables or the
// reduced list of moves; the records are decoded bit by bit.  btm_compound/compounds.py compares the 33 moves with real cubes.
#pragma clang diagnostic ignored "-Wreturn-type"
#define main ms3_main
#include "../merged_stage3_btmc.cpp"
#undef main
#include <fstream>
#include <sstream>

static void decode(const u8* r, vector<int>& v) {  // Rice code of the gaps, one bit at a time
  u64 h = 0;
  for (int i = 0; i < 8; i++) h |= (u64)r[i] << 8 * i;
  const int n = h >> 24 & 0x7FFF, k = h >> 39 & 15, bytes = h >> 43;
  size_t b = 0;
  auto bit = [&] {
    CHECK(b < 8u * bytes, "record too short");
    const int x = r[8 + b / 8] >> b % 8 & 1;
    b++;
    return x;
  };
  v.clear();
  int c = -1;
  for (int i = 0; i < n; i++) {
    int q = 0, z = 0;
    while (bit()) q++;
    for (int j = 0; j < k; j++) z |= bit() << j;
    c += (q << k) + z + 1;
    CHECK(c < NC, "column");
    v.push_back(c);
  }
  CHECK((b + 7) / 8 == (size_t)bytes, "record length");
}
struct Where {
  u32 row;
  int g;
};
static Where whereIs(const u8* p) {
  int g;
  const u64 q = rowcanonSlow(p, g);
  return {probe(q, slotOf(q)), g};
}
static void moved(const Mv& m, const u8* p, u8* o) {
  for (int i = 0; i < 12; i++) o[m.L[i]] = m.H[p[i]];
}
typedef array<u64, NW> Set;
static void toSet(const vector<int>& v, Set& s) {
  s.fill(0);
  for (int c : v) s[c >> 6] |= 1ull << (c & 63);
}

// ---- certificates of rescue.cpp
struct Cube {  // which place every piece of the start position is on now: 24 corner stickers, 24 wings, 24 centre spots
  int c[24], w[24], x[24];
  Cube() {
    for (int i = 0; i < 24; i++) c[i] = w[i] = x[i] = i;
  }
  template<class P> void act(const P& m) {
    for (int i = 0; i < 24; i++) {
      c[i] = m.c[c[i]];
      w[i] = m.w[w[i]];
      x[i] = m.x[x[i]];
    }
  }
  u32 spots(u32 s) const {
    u32 o = 0;
    for (int i = 0; i < 24; i++)
      if (s >> i & 1) o |= 1u << x[i];
    return o;
  }
  int cornerParity() const {
    vector<int> q(8);
    for (int i = 0; i < 24; i++) q[CCUB[i]] = CCUB[c[i]];
    return sgnv(q);
  }
};
static const BM& turnOf(int ax, int i, int j, int t) {
  for (auto& m : BMV)
    if (m.ax == ax && m.i == i && m.j == j && m.t == t) return m;
  die("no such turn");
}
static void checkLine(const string& line, size_t no, const vector<const u8*>& rec, atomic<u64>& sols, atomic<u64>& variants, atomic<int>& most) {
  // position P, one move before the end of stage 1: C spots of the U/D colours, B of colour B, Q of both F/B colours, p wing parity;
  // wings of pair i on places s[i], t[i]
  istringstream in(line);
  int n0, p, s[12], t[12], num[24], mate[24];
  u32 C, B, Q, all = 0;
  in >> n0 >> C >> B >> Q >> p;
  for (int i = 0; i < 12; i++) {
    in >> s[i] >> t[i];
    CHECK(in && s[i] >= 0 && s[i] < 24 && t[i] >= 0 && t[i] < 24, "line %zu: pairing", no);
    all |= 1u << s[i] | 1u << t[i];
    num[s[i]] = num[t[i]] = i;
    mate[s[i]] = t[i];
    mate[t[i]] = s[i];
  }
  const u32 side = 0xFFFFFF ^ Q;
  CHECK(all == 0xFFFFFF && Q < 1u << 24 && !(C & ~side) && !(B & ~Q) && __builtin_popcount(Q) == 8 && __builtin_popcount(B) == 4 &&
            __builtin_popcount(C) == 8 && (p == 0 || p == 1),
        "line %zu: position", no);
  vector<u32> four;
  for (u32 m = 0; m < 256; m++)
    if (__builtin_popcount(m) == 4) four.push_back(m);
  auto spread = [](u32 m, u32 on) {  // the subset of the 8 spots "on" with the numbers in m
    u32 o = 0;
    for (int i = 0; on; on &= on - 1, i++)
      if (m >> i & 1) o |= on & -on;
    return o;
  };
  vector<bool> settled(4 * 9800, false);
  int n = 0;
  string word;
  CHECK(!(in >> word) || word == "|", "line %zu: format", no);
  while (word == "|") {
    n++;
    int m, r, b;
    u32 W, D, Lc, Bc;
    in >> m >> r >> W >> D >> Lc >> Bc >> b >> word;
    CHECK(in && word == ":" && m >= 0 && m < NBM && r >= 0 && r < 48 && SYM[r].det == 1, "line %zu: solution", no);
    // W has one wing of every pair, and calling them low is legal: the permutation (low homes -> W, their partners -> the partners) has parity p
    vector<int> perm(24);
    for (int i = 0, z = 0; i < 24; i++)
      if (W >> i & 1) {
        CHECK(!(W >> mate[i] & 1) && z < 12, "line %zu: labelling", no);
        perm[lo[z]] = i;
        perm[hi[z++]] = mate[i];
      }
    CHECK(__builtin_popcount(W) == 12 && sgnv(perm) == p, "line %zu: illegal labelling", no);
    // the last move of stage 1 and a turn of the cube
    Cube x;
    x.act(BMV[m]);
    x.act(SYM[r]);
    CHECK(x.spots(Q) == ::FBs && iF.count(x.spots(B)), "line %zu: not a goal of stage 1", no);
    int moves = 0;
    while (in >> word && word != "|") {
      const int z = stoi(word);
      CHECK(z >= 0 && z < 67, "line %zu: move", no);
      if (z < 63) x.act(BMV[z]);
      else {  // the inner block turned the other way, then the whole cube: both outer layers
        const int ax = (z - 63) / 2, tt = z % 2 ? 1 : 3;
        Cube y = x;
        y.act(turnOf(ax, 0, 0, tt));
        y.act(turnOf(ax, 3, 3, tt));
        x.act(turnOf(ax, 1, 2, 4 - tt));
        bool same = false;
        for (auto& rot : SYM) {
          if (rot.det != 1 || same) continue;
          Cube v = x;
          v.act(rot);
          if (!memcmp(&v, &y, sizeof v)) {
            same = true;
            x = v;
          }
        }
        CHECK(same, "compound");
      }
      moves++;
    }
    CHECK(moves == 9, "line %zu: %d moves", no, moves);
    if (!in) word.clear();
    // the variants, one by one
    for (int cc = 0; cc < 2; cc++) {
      const u32 Cs = cc ? side ^ C : C, Os = side ^ Cs;
      Cube y = x;
      if (y.spots(Cs) == ::RLs)
        for (auto& rot : SYM) {
          if (rot.det != 1) continue;
          Cube v = x;
          v.act(rot);
          if (v.spots(Cs) == UDs && v.spots(Q) == ::FBs) {
            y = v;
            break;
          }
        }
      CHECK(y.spots(Cs) == UDs && y.spots(Os) == ::RLs, "line %zu: centres", no);
      u8 pi[12];
      vector<int> order(12), pp(12);
      int at[24];
      for (int i = 0; i < 24; i++) at[y.w[i]] = i;
      for (int j = 0; j < 12; j++) {
        const int w = at[lo[j]], h = inH[y.w[mate[w]]];
        CHECK(h >= 0, "line %zu: a pair has both wings on one side", no);
        pi[j] = pp[j] = h;
        order[j] = num[w];
      }
      CHECK(!sgnv(pp), "line %zu: odd matching", no);
      const int par0 = sgnv(order) ^ y.cornerParity();
      const Where at3 = whereIs(pi);
      vector<int> v;
      decode(rec[at3.row], v);
      Set deep;
      toSet(v, deep);
      int dTo[70], lTo[70];
      for (int i = 0; i < 70; i++) {
        dTo[i] = iU.at(y.spots(spread(four[i], Cs)));
        lTo[i] = iR.at(y.spots(spread(four[i], Os)));
      }
      for (int ff = 0; ff < 2; ff++) {
        const int fb = iF.at(y.spots(ff ? Q ^ B : B));
        for (int d = 0; d < 70; d++)
          for (int l = 0; l < 70; l++)
            for (int z = 0; z < 2; z++) {
              const int e = sc[at3.g][red[((dTo[d] * 70 + lTo[l]) * 12 + fb) * 2 + (z ^ par0)]];
              if (!(deep[e >> 6] >> (e & 63) & 1)) settled[(((cc * 2 + ff) * 70 + d) * 70 + l) * 2 + z] = true;
            }
      }
    }
  }
  const size_t ok = count(settled.begin(), settled.end(), true);
  CHECK(ok == settled.size(), "line %zu: %zu variants have no solution", no, settled.size() - ok);
  sols += n;
  variants += settled.size();
  for (int x = most; n > x && !most.compare_exchange_weak(x, n);) {}
}

int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  CHECK(ac >= 3, "usage: see the head of the file");
  const string mode = av[2];
  startWatchdog();
  workDir = av[1];
  setupGeometry();
  setupColumns();
  setupSymV();
  enumerateRows();
  vector<const u8*> rec(NROWS, nullptr);
  u64 states = 0;
  for (int i = 0; i < NR2; i++) {
    size_t n;
    const u8* p = loadShard(i, n);
    for (size_t a = 0; a < n; a += recSize(p + a)) {
      const u32 id = recId(p + a);
      CHECK(id < NROWS && !rec[id], "row twice");
      rec[id] = p + a;
      states += (u64)(64 / stabN[id]) * recCount(p + a);
    }
  }
  for (auto p : rec) CHECK(p, "row missing");
  printf("res13: %llu of %llu states (%.4f%%)  [%.0fs, %.2f GB]\n", states, ALL_STATES, 100.0 * states / ALL_STATES, el(), footprint() / 1e9);
  auto in = [&](const u8* p, int c) {  // is the state (p, full column c) in the set?
    const Where w = whereIs(p);
    vector<int> v;
    decode(rec[w.row], v);
    return binary_search(v.begin(), v.end(), (int)sc[w.g][red[c]]);
  };

  if (mode == "tail") {
    atomic<u64> n(0), stuck(0), used[33], rows(0);
    for (auto& x : used) x = 0;
    par(NROWS, 512, [&](size_t a, size_t b, int) {
      vector<int> v, w, left;
      Set s;
      for (size_t i = a; i < b; i++) {
        decode(rec[i], v);
        if (v.empty()) continue;
        rows++;
        n += (u64)(64 / stabN[i]) * v.size();
        u8 p[12], q[12];
        unpack48(rkey[i], p);
        for (size_t m = 0; m < mvs.size() && !v.empty(); m++) {  // keep the columns that this move does not take out of the set
          moved(mvs[m], p, q);
          const Where t = whereIs(q);
          decode(rec[t.row], w);
          toSet(w, s);
          left.clear();
          for (int c : v) {
            const int e = sc[t.g][red[mvs[m].c[repc[c]]]];
            if (s[e >> 6] >> (e & 63) & 1) left.push_back(c);
          }
          used[m] += v.size() - left.size();
          v.swap(left);
        }
        stuck += v.size();
      }
    });
    CHECK(n == states, "count");
    printf("%llu states in %llu rows were tested with %zu moves: %llu have no neighbour within 13 moves\n", (u64)n, (u64)rows, mvs.size(),
           (u64)stuck);
    printf(stuck ? "FAILED: the maximum depth is more than 14"
                 : "RESULT: the maximum depth is 14, and the states of res13 are exactly those at depth 14");
    printf("  [%.0fs, peak %.2f GB]\n", el(), peakMem / 1e9);
    return stuck != 0;
  }

  if (mode == "halfturns") {
    vector<int> h;
    vector<string> nm;
    for (size_t m = 0; m < mvs.size(); m++)
      if (mvs[m].ax == 2) {
        CHECK(mvs[m].t == 2, "F/B moves are half turns");
        h.push_back(m);
        nm.push_back(mvs[m].i == mvs[m].j ? to_string(mvs[m].i) : to_string(mvs[m].i) + "-" + to_string(mvs[m].j));
      }
    CHECK(h.size() == 7, "7 half turns");
    // The rows are representatives, and symmetries exchange the layers 0 <-> 3 and 1 <-> 2: only the mean over a half turn and its mirror image is a
    // number of states.
    atomic<u64> joined[7], hist[8];
    for (auto& x : joined) x = 0;
    for (auto& x : hist) x = 0;
    par(NROWS, 512, [&](size_t a, size_t b, int) {
      vector<int> v, w;
      vector<u8> cnt;
      Set s;
      for (size_t i = a; i < b; i++) {
        decode(rec[i], v);
        if (v.empty()) continue;
        const u64 weight = 64 / stabN[i];
        cnt.assign(v.size(), 0);
        u8 p[12], q[12];
        unpack48(rkey[i], p);
        for (int j = 0; j < 7; j++) {
          moved(mvs[h[j]], p, q);
          const Where t = whereIs(q);
          decode(rec[t.row], w);
          toSet(w, s);
          u64 k = 0;
          for (size_t z = 0; z < v.size(); z++) {
            const int e = sc[t.g][red[mvs[h[j]].c[repc[v[z]]]]];
            const bool x = s[e >> 6] >> (e & 63) & 1;
            k += x;
            cnt[z] += x;
          }
          joined[j] += weight * k;
        }
        for (u8 x : cnt) hist[x] += weight;
      }
    });
    auto mirror = [&](int j) {
      for (int k = 0; k < 7; k++)
        if (mvs[h[k]].i == 3 - mvs[h[j]].j && mvs[h[k]].j == 3 - mvs[h[j]].i) return k;
      return -1;
    };
    for (int j = 0; j < 7; j++) {
      const u64 x = joined[j] + joined[mirror(j)];
      CHECK(x % 2 == 0, "odd");
      printf("  half turn of the F/B layers %-4s joins %llu states at depth 14 to another one (%.3f%%)\n", nm[j].c_str(), x / 2, 50.0 * x / states);
    }
    printf("  number of the 7 half turns that lead to another state at depth 14:");
    for (int x = 0; x < 8; x++) printf("  %d: %.3f%%", x, 100.0 * hist[x] / states);
    printf("\n%s  [%.0fs, peak %.2f GB]\n",
           hist[0] == states ? "PASS: no half turn joins two of them" : "FAIL: the last-move trick at the end of stage 2 does not save a move", el(),
           peakMem / 1e9);
    return 0;
  }

  if (mode == "pick") {  // claims: 14 = exactly 14, 113 = at most 13
    CHECK(ac == 6, "pick N SEED OUT");
    const int N = atoi(av[3]);
    mt19937_64 rng(atoll(av[4]));
    FILE* f = fopen(av[5], "w");
    CHECK(f, "cannot write %s", av[5]);
    auto put = [&](const u8* p, int c, bool far) {
      for (int i = 0; i < 12; i++) fprintf(f, "%d ", p[i]);
      fprintf(f, "%d %d\n", c, far ? 14 : 113);
    };
    int far = 0;
    for (int i = 0; i < N; i++) {
      const St s = randomState(rng);
      const bool x = in(s.p, s.c);
      far += x;
      put(s.p, s.c, x);
    }
    vector<u32> sym;
    for (u32 i = 0; i < NROWS; i++)
      if (stabN[i] > 1) sym.push_back(i);
    int members = 0, others = 0;
    for (int kind = 0; kind < 2; kind++)
      for (int k = 0; k < N / 4;) {
        const u32 i = kind ? sym[rng() % sym.size()] : rng() % NROWS;
        vector<int> v;
        decode(rec[i], v);
        const bool want = !kind || k % 2;  // of the rows with symmetries also states that are not in the set
        if (want && v.empty()) continue;
        int c;
        if (want) c = v[rng() % v.size()];
        else do
            c = rng() % NC;
          while (binary_search(v.begin(), v.end(), c));
        // a random image of the representative
        const Sy& g = sy[rng() % 16];
        u8 p[12], q[12];
        unpack48(rkey[i], p);
        symp(g, p, q);
        const int c2 = g.c[rng() % 4][repc[c]];
        CHECK(in(q, c2) == want, "an image has another status");
        put(q, c2, want);
        (want ? members : others)++;
        k++;
      }
    fclose(f);
    printf("%d random states, %d of them in the set; %d random members; %d random non-members from rows with symmetries\n", N, far, members, others);
    return 0;
  }

  if (mode == "cert") {
    ifstream f(av[3]), bad;
    CHECK(f, "cannot open %s", av[3]);
    if (ac > 4) {
      bad.open(av[4]);
      CHECK(bad, "cannot open %s", av[4]);
    }
    vector<string> lines;
    for (string l; getline(f, l);) {
      lines.push_back(l);
      if (ac <= 4) continue;
      string b;
      CHECK(getline(bad, b), "%s has fewer lines", av[4]);
      istringstream x(l), y(b);
      u32 u, v;
      for (int i = 0; i < 29; i++) CHECK(x >> u && y >> v && u == v, "line %zu: another position than in %s", lines.size(), av[4]);
    }
    string rest;
    CHECK(ac <= 4 || !getline(bad, rest), "%s has more lines", av[4]);
    atomic<u64> sols(0), variants(0);
    atomic<int> most(0);
    par(lines.size(), 4, [&](size_t a, size_t b, int) {
      for (size_t i = a; i < b; i++) checkLine(lines[i], i + 1, rec, sols, variants, most);
    });
    printf("%zu positions, %llu solutions of 1 + 9 block turns, at most %d for one position: every one of the %llu variants has a solution that ends "
           "within 13 moves\n"
           "RESULT: certificate correct  [%.0fs, peak %.2f GB]\n",
           lines.size(), (u64)sols, (int)most, (u64)variants, el(), peakMem / 1e9);
    return 0;
  }

  CHECK(mode == "member" && ac == 4, "mode");
  FILE* f = fopen(av[3], "r");
  CHECK(f, "cannot open %s", av[3]);
  char line[4096];
  int n = 0, yes = 0;
  while (fgets(line, sizeof line, f)) {
    int v[13];
    char *q = line, *e;
    bool ok = true;
    for (int& x : v) {
      x = strtol(q, &e, 10);
      ok &= e != q;
      q = e;
    }
    if (!ok) continue;
    u8 p[12];
    for (int i = 0; i < 12; i++) p[i] = v[i];
    const bool x = in(p, v[12]);
    n++;
    yes += x;
    line[strcspn(line, "\n")] = 0;
    printf("%s  %s\n", x ? "at depth 14:" : "within 13:  ", line);
  }
  printf("%d states, %d at depth 14\n", n, yes);
}
