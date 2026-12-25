// bad12.cpp -- lists ALL positions one move before the end of a 7-move stage 1 from which stage 2 cannot be put within 8 moves.
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/bad12" bad12.cpp
//   S2_DIR=<folder of R_BTM_ext47_8.bin> S2_THREADS=8 nice -n 10 "$TMPDIR/bad12" OUT K N       the cases n with n % N == K
//   S2_DIR=... S2_THREADS=8 nice -n 10 "$TMPDIR/bad12" OUT case n                              one case
//   The table comes from  S2_SAVE="8 9" S2_DIR=<folder> stage2z 2 ext47  (../merge12, 122 s, 5.7 GB).  BAD12_SEED=s: other search orders, same list.
//
// Let P be a position after 6 moves of a shortest 7-move stage 1.  Every block turn m (and then a turn r of the whole cube) that takes P to a goal of
// stage 1 is an ending of the same cost; there are 6 up to turns that keep the F/B axis.  P is BAD if for none of its endings, under none of the
// 2,048 legal labellings of its wing pairs, stage 2 is within 8 moves.
// CASES.  P matters only through the spots Q of the F/B colours, the spots B of colour B, the spots C of the U/D colours, the parity p of the wing
//   permutation, and the pairing of the wings.  Stage 2 does not tell colour B from F, nor the U/D colours from the R/L colours.  One (Q, B, C) of
//   every class under the 48 symmetries of the cube and these two exchanges is a case, with p = 0 and p = 1.  The orbits add up to
//   102 x 12,870 = all (Q, B, C) at distance 1 from the goals of stage 1 (checked).
//   Do NOT take one end position E of every class together with one last move of every group of last moves, as the main program of
//   ../merge12/s12x.cpp does: the symmetries permute the groups, but not the last moves chosen to stand for them, and 430 of the 15,056 cases are
//   left out.
// THE SEARCH.  Same tree as in s12x.cpp: fix the set S0 of the "smaller" places of all pairs, then pair them up one by one and drop every branch in
//   which some legal labelling is already reached by some ending.  It goes on after a hit.  A pairing has one S0 and one assignment, so it is
//   found once.
//   The next place to get a partner is the one, low or high, with the fewest partners left (s12x.cpp looks at one side only).
//   The table is stored by columns, so that the 2,704,156 labellings of one column are looked up within the processor cache (about 10 ms).
//   Short searches run side by side.  The long ones come last, with all threads on one search and an order of the places improved by hill climbing.
// CHECKS.  The number of reached start states equals the log of stage2z; planted pairings are found, exactly once; every hit is re-checked
//   labelling by labelling, directly from the table; the list of a case is closed under the symmetries that keep the case.
// OUT: one line per bad position, "n  C B Q p  s0 t0 s1 t1 ..": number of the case, the three sets of spots as 24-bit masks, wing parity, wing pairs.
#define main s12x_main
#include "../merge12/s12x.cpp"
#undef main

struct ColTable {  // R_8 by columns: bit "row" of column (c*nf+i)*2+p
  size_t W, NCOL;
  vector<u64> d;
  static void transpose(u64* a) {  // 64 x 64 bits; bit j of a[i] goes to bit i of a[j]
    u64 m = 0x00000000FFFFFFFFull;
    for (int j = 32; j; j >>= 1, m ^= m << j)
      for (int k = 0; k < 64; k = (k + j + 1) & ~j) {
        const u64 t = (a[k] >> j ^ a[k + j]) & m;
        a[k] ^= t << j;
        a[k + j] ^= t;
      }
  }
  ColTable(const Model& M, const string& fn) : W((M.NR + 63) / 64), NCOL((size_t)M.NC * 12) {
    const size_t B = (NCOL + 7) / 8;
    const int fd = open(fn.c_str(), O_RDONLY);
    CHECK(fd >= 0 && (size_t)lseek(fd, 0, SEEK_END) == B * M.NR, "cannot use %s", fn.c_str());
    CHECK(footprint() + 8 * W * NCOL < MEM_CAP, "table does not fit");
    d.assign(W * NCOL, 0);
    par(
        W,
        [&](size_t a, size_t b, int) {
          vector<u8> buf(64 * B + 8);
          for (size_t w = a; w < b; w++) {
            const size_t rows = min<size_t>(64, M.NR - 64 * w);
            fill(buf.begin(), buf.end(), 0);
            CHECK(pread(fd, buf.data(), rows * B, 64 * w * B) == (ssize_t)(rows * B), "read");
            for (size_t c = 0; c < NCOL; c += 64) {
              u64 x[64] = {0};
              for (size_t r = 0; r < rows; r++) memcpy(&x[r], &buf[r * B + c / 8], min<size_t>(8, B - c / 8));
              transpose(x);
              for (size_t j = 0; j < 64 && c + j < NCOL; j++) d[(c + j) * W + w] = x[j];
            }
          }
        },
        4);
    close(fd);
  }
};
struct Ending {  // block turn m, then turn r of the whole cube
  int m, r;
  MT w, back;  // on wing sets, and its inverse
  u32 q;       // the column at the end: classes of the U/D spots and of the F/B pattern
  int p;       // wing parity at the end
};
struct Case {  // a position P without its wing pairing
  u32 C, B, Q;
  int p;
};
struct Setting {
  const Model& M;
  const Cols& C;
  const ColTable& t;
  bool R(u32 S, u32 q, int p) const {
    const u32 c = M.cls[M.rank(S)];
    return t.d[((size_t)C.act[c & 31][q] * 2 + p) * t.W + (c >> 11)] >> (c >> 5 & 63) & 1;
  }
  // reached = all labellings S that some ending puts within 8, one bit for each of the 2^24 sets of places; the first version is for one thread
  void reached1(const vector<Ending>& G, vector<u64>& bm) const {
    bm.assign(1 << 18, 0);
    for (auto& e : G) {
      const u64* col[32];
      for (int a = 0; a < 32; a++) col[a] = &t.d[((size_t)C.act[a][e.q] * 2 + e.p) * t.W];
      for (size_t i = 0; i < M.sets.size(); i++) {
        const u32 c = M.cls[i];
        if (col[c & 31][c >> 11] >> (c >> 5 & 63) & 1) {
          const u32 S = e.back(M.sets[i]);
          bm[S >> 6] |= 1ull << (S & 63);
        }
      }
    }
  }
  u64 reached(const vector<Ending>& G, vector<u64>& bm) const {
    vector<const u64*> col;
    for (auto& e : G)
      for (int a = 0; a < 32; a++) col.push_back(&t.d[((size_t)C.act[a][e.q] * 2 + e.p) * t.W]);
    bm.assign(1 << 18, 0);
    atomic<u64> n(0);
    par(
        1 << 18,
        [&](size_t a, size_t b, int) {  // the sets of one word share all places from 6 on
          u64 m = 0;
          for (size_t w = a; w < b; w++) {
            const int need = 12 - __builtin_popcountll(w);
            if (need < 0 || need > 6) continue;
            u64 x = 0;
            for (u32 v = 0; v < 64; v++)
              if (__builtin_popcount(v) == need)
                for (size_t j = 0; j < G.size(); j++) {
                  const u32 c = M.cls[M.rank(G[j].w(w << 6 | v))];
                  if (col[32 * j + (c & 31)][c >> 11] >> (c >> 5 & 63) & 1) {
                    x |= 1ull << v;
                    break;
                  }
                }
            bm[w] = x;
            m += __builtin_popcountll(x);
          }
          n += m;
        },
        4096);
    return n;
  }
};
typedef array<u8, 24> Pairing;  // s0 t0 s1 t1 ..

struct Enum {  // one thread's search in one class
  const u64* bm;
  const int p, *ord;
  u64 nodes = 0, budget = ~0ull;
  vector<Pairing> out;
  u32 S0 = 0, sb[12], tb[12], E[2048], O[2048];
  int cas = 0, nE = 0, nO = 0, asg[12];
  u8 sp[12], tp[12];
  Enum(const vector<u64>& b, int parity, const int* o) : bm(b.data()), p(parity), ord(o) {}
  bool reached(u32 s) const { return bm[s >> 6] >> (s & 63) & 1; }
  void dfs(u32 unS, u32 unT, const u16* cand) {  // unS, unT = places without a partner; cand[i] = possible partners of s_i
    if (++nodes > budget) return;
    if (!unS) {
      Pairing r;
      u8 s[12], t[12];
      for (int i = 0; i < 12; i++) {
        r[2 * i] = s[i] = sp[i];
        r[2 * i + 1] = t[i] = tp[asg[i]];
      }
      if (signMS(s, t) == (p ^ cas)) out.push_back(r);  // otherwise the labellings that were tested are the illegal ones
      return;
    }
    // branch on the place with the fewest partners, on either side
    int best = -1, fewest = 99;
    bool onT = false;
    u8 cnt[12] = {};
    for (u32 v = unS; v; v &= v - 1) {
      const int i = __builtin_ctz(v), n = __builtin_popcount(cand[i]);
      if (n < fewest) fewest = n, best = i;
      for (u32 y = cand[i]; y; y &= y - 1) cnt[__builtin_ctz(y)]++;
    }
    for (u32 y = unT; y; y &= y - 1) {
      const int r = __builtin_ctz(y);
      if (cnt[r] < fewest) fewest = cnt[r], best = r, onT = true;
    }
    const int e0 = nE, o0 = nO;
    for (u32 v = onT ? unS : cand[best]; v; v &= v - 1) {
      const int x = __builtin_ctz(v), i0 = onT ? x : best, q = onT ? best : x;
      if (!(cand[i0] >> q & 1)) continue;
      const u32 w = sb[i0] | tb[q];
      asg[i0] = q;
      for (int k = 0; k < o0; k++) E[e0 + k] = O[k] ^ w;
      for (int k = 0; k < e0; k++) O[o0 + k] = E[k] ^ w;
      nE = e0 + o0;
      nO = o0 + e0;
      const u32* Lk = cas ? E + e0 : O + o0;  // S0 ^ Lk[k] ^ (new pair) must be unreached; the Lk[k] contain w
      const int nL = cas ? o0 : e0;
      u16 c2[12];
      const u32 uS = unS & ~(1u << i0), uT = unT & ~(1u << q);
      u32 any = 0;
      bool ok = true;
      for (int n = 0; n < 12 && ok; n++)  // those with few candidates first
        for (u32 z = uS; z && ok; z &= z - 1) {
          const int i = __builtin_ctz(z);
          const u32 c = cand[i] & uT;
          if (__builtin_popcount(c) != n) continue;
          u32 keep = 0;
          for (u32 y = c; y; y &= y - 1) {
            const int r = __builtin_ctz(y);
            const u32 b = S0 ^ sb[i] ^ tb[r];
            int k = 0;
            while (k < nL && !reached(b ^ Lk[k])) k++;
            if (k == nL) keep |= 1u << r;
          }
          c2[i] = keep;
          any |= keep;
          ok = keep;
        }
      if (ok && !(uT & ~any)) dfs(uS, uT, c2);
      nE = e0;
      nO = o0;
      if (nodes > budget) return;
    }
  }
  void root(u32 x, int c) {  // x = S0 as a set of ranks in the order ord; c = 1: S0 itself is not a legal labelling
    u32 s = 0;
    int a = 0, b = 0, sr[12], tr[12];
    for (int i = 0; i < 24; i++)
      if (x >> i & 1) {
        s |= 1u << ord[i];
        sr[a] = i;
        sp[a] = ord[i];
        sb[a++] = 1u << ord[i];
      } else {
        tr[b] = i;
        tp[b] = ord[i];
        tb[b++] = 1u << ord[i];
      }
    if (!c && reached(s)) return;
    S0 = s;
    cas = c;
    u16 cand[12];
    for (int i = 0; i < 12; i++) {
      u32 m = 0;
      for (int j = 0; j < 12; j++)
        if (tr[j] > sr[i] && !(c && reached(s ^ sb[i] ^ tb[j]))) m |= 1u << j;
      if (!m) return;
      cand[i] = m;
    }
    E[0] = 0;
    nE = 1;
    nO = 0;
    dfs(4095, 4095, cand);
  }
};
// Orders of the places.  The best start is "low places first": then S0 has many low places, and labellings near LOW are often reached.
// Here "low" means the places from which the first ending leads to LOW.
typedef array<int, 24> Order;
static Order lowFirst(u32 low) {
  Order o;
  int n = 0;
  for (int c = 0; c < 2; c++)
    for (int i = 0; i < 24; i++)
      if ((low >> i & 1) != c) o[n++] = i;
  return o;
}
static vector<u32> sampleOf(const vector<u32>& B, int n, mt19937& g) {
  vector<u32> v;
  for (int i = 0; i < n; i++) v.push_back(B[g() % B.size()]);
  return v;
}
static u64 costOf(const vector<u32>& smp, const vector<u64>& bm, int p, const Order& o,
                  u64 limit) {  // nodes on the sample; stops when they pass the limit
  Enum X(bm, p, o.data());
  X.budget = limit;
  for (u32 x : smp)
    for (int c = 0; c < 2 && X.nodes <= limit; c++) X.root(x, c);
  return X.nodes;
}
// Hill climbing with all threads: exchange two places or move one, keep what makes the sample cheaper.
static Order climb(const vector<u32>& B, const vector<u64>& bm, int p, u32 seed, Order o, int sample, double seconds) {
  mt19937 g(seed);
  const vector<u32> smp = sampleOf(B, sample, g);
  u64 best = costOf(smp, bm, p, o, ~0ull);
  mutex m;
  const double end = el() + seconds;
  par(
      T,
      [&](size_t, size_t, int th) {
        mt19937 h(seed + 1000 + th);
        while (el() < end) {
          Order a;
          u64 lim;
          {
            lock_guard<mutex> l(m);
            a = o;
            lim = best;
          }
          const int x = h() % 24, y = h() % 24;
          if (x == y) continue;
          if (h() & 1) swap(a[x], a[y]);
          else if (x < y) rotate(a.begin() + x, a.begin() + x + 1, a.begin() + y + 1);
          else rotate(a.begin() + y, a.begin() + x, a.begin() + x + 1);
          const u64 c = costOf(smp, bm, p, a, lim);
          lock_guard<mutex> l(m);
          if (c < best) {
            best = c;
            o = a;
          }
        }
      },
      1);
  return o;
}
static set<pair<int, int>> pairsOf(const Pairing& r) {
  set<pair<int, int>> v;
  for (int i = 0; i < 12; i++) v.insert(minmax<int>(r[2 * i], r[2 * i + 1]));
  return v;
}
static vector<u32> legal(const Pairing& r, int p) {  // the 2,048 legal labellings
  u8 s[12], t[12];
  u32 s0 = 0, all = 0;
  for (int i = 0; i < 12; i++) {
    s0 |= 1u << (s[i] = r[2 * i]);
    all |= 1u << r[2 * i] | 1u << (t[i] = r[2 * i + 1]);
  }
  CHECK(all == ALL, "not a pairing");
  const int par_ = signMS(s, t) ^ p;
  vector<u32> v;
  for (u32 f = 0; f < 4096; f++)
    if ((__builtin_popcount(f) & 1) == par_) {
      u32 W = s0;
      for (int i = 0; i < 12; i++)
        if (f >> i & 1) W ^= 1u << s[i] | 1u << t[i];
      v.push_back(W);
    }
  CHECK(v.size() == 2048, "labellings");
  return v;
}

// ---- the cases
static u32 turned(const u8* d, u32 s) { return alt::img(d, s); }
struct Cases {
  vector<Case> v;                    // sorted; p = 0 and p = 1 follow each other
  vector<int> rot, frame;            // rows of SYM: the 24 rotations; the 8 of them that keep the F/B axis
  set<pair<u32, u32>> goal, before;  // (Q, B) of the 36 goals of stage 1, and of the 102 positions one move before them
  alt::Frame F;
  vector<alt::Perm> R1;
  static array<u32, 3> least(const vector<MT>& sx, u32 C, u32 B, u32 Q) {  // the smallest image (Q, B, C)
    array<u32, 3> best{~0u, 0, 0};
    for (auto& s : sx) {
      const u32 q = s(Q), b = s(B), c = s(C);
      best = min(best, {q, min(b, q ^ b), min(c, ALL ^ q ^ c)});
    }
    return best;
  }
  Cases(const Model& M) {
    for (int s = 0; s < 48; s++)
      if (SYM[s].det == 1) {
        rot.push_back(s);
        if (turned(SYM[s].x, FBs) == FBs) frame.push_back(s);
        for (u32 b : M.pat12) goal.insert({turned(SYM[s].x, FBs), turned(SYM[s].x, b)});
      }
    CHECK(rot.size() == 24 && frame.size() == 8 && goal.size() == 36, "goals of stage 1");
    for (int s : frame) R1.push_back(alt::ofSym(s));
    for (auto& g : goal)
      for (int m = 0; m < NBM; m++) {
        const pair<u32, u32> x{turned(BMV[m].x, g.first), turned(BMV[m].x, g.second)};
        if (!goal.count(x)) before.insert(x);
      }
    CHECK(before.size() == 102, "%zu positions of the F/B colours one move before a goal, not 102", before.size());
    vector<MT> sx;
    for (int s = 0; s < 48; s++) sx.push_back(mk(SYM[s].x));
    set<pair<u32, u32>> pat;  // one (Q, B) of every class is enough
    for (auto& x : before) {
      pair<u32, u32> m{~0u, 0};
      for (auto& s : sx) m = min(m, {s(x.first), min(s(x.second), s(x.first) ^ s(x.second))});
      pat.insert(m);
    }
    u64 all = 0;
    for (auto& x : pat) {
      int orbit = 0;
      vector<MT> stab;  // the least image has the same (Q, B), so only these matter
      for (auto& y : before) {
        bool in = false;
        for (auto& s : sx) in |= s(x.first) == y.first && (s(x.second) == y.second || (s(x.first) ^ s(x.second)) == y.second);
        orbit += in;
      }
      for (auto& s : sx)
        if (s(x.first) == x.first && (s(x.second) == x.second || s(x.second) == (x.first ^ x.second))) stab.push_back(s);
      const u32 rest = ALL ^ x.first;
      u64 seen = 0;
      for (u32 z = 0; z < 65536; z++) {
        if (__builtin_popcount(z) != 8) continue;
        const u32 c = pdepS(z, rest);
        bool least_ = true;
        set<u32> orb;
        for (auto& s : stab) {
          const u32 d = s(c);
          orb.insert(d);
          orb.insert(rest ^ d);
          if (min(d, rest ^ d) < c) {
            least_ = false;
            break;
          }
        }
        if (!least_) continue;
        seen += orb.size();
        CHECK((least(sx, c, x.second, x.first) == array<u32, 3>{x.first, x.second, c}), "representative of a case");
        for (int p = 0; p < 2; p++) v.push_back({c, x.second, x.first, p});
      }
      CHECK(seen == 12870, "the classes of C do not add up");
      all += orbit * seen;
    }
    CHECK(all == 102 * 12870, "the cases stand for %llu positions, not 102 x 12,870", all);
    printf("%zu cases; they stand for all 102 x 12,870 x 2 positions of the centres and the wing parity one move before a goal of stage 1  [%.0fs]\n",
           v.size(), el());
  }
  vector<Ending> endings(const Model& M, const Cols& C, const Case& x) const {
    map<alt::Perm, Ending> e;
    for (int m = 0; m < NBM; m++)
      for (int r : rot) {
        const u32 q = turned(SYM[r].x, turned(BMV[m].x, x.Q)), b = turned(SYM[r].x, turned(BMV[m].x, x.B));
        if (q != FBs || !count(M.pat12.begin(), M.pat12.end(), b)) continue;
        const alt::Perm h = alt::after(alt::ofSym(r), alt::ofMove(m));
        const u32 c = turned(h.x, x.C);
        const int f = C.pos[M.fidx(b)];
        CHECK(f >= 0, "F/B pattern");
        e.emplace(alt::canonical(R1, h), Ending{m, r, mk(h.w), mk(alt::inverse(h).w), (u32)(M.cidx(c) * C.nf + f), x.p ^ alt::odd(h.w, 24)});
      }
    vector<Ending> v_;
    for (auto& y : e) v_.push_back(y.second);
    CHECK(v_.size() == 6, "%zu endings", v_.size());
    return v_;
  }
};

int main(int ac, char** av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  CHECK(ac >= 4, "usage: bad12 OUT K N | bad12 OUT case n");
  startWatchdog();
  Model M(2, EXT47);
  Cols C(M);
  CHECK(C.nf == 6 && M.NC == 6435, "columns");
  const Cases P(M);
  const vector<u32> B = ballots();
  const u32 seed = getenv("BAD12_SEED") ? atoi(getenv("BAD12_SEED")) : 7;
  ColTable t(M, string(getenv("S2_DIR") ? getenv("S2_DIR") : ".") + "/R_BTM_ext47_8.bin");
  Setting L{M, C, t};
  {
    vector<u64> acc(T, 0);
    par(t.NCOL, [&](size_t a, size_t b, int th) {
      for (size_t c = a; c < b; c++)
        for (u32 r = 0; r < M.NR; r++) acc[th] += (t.d[c * t.W + (r >> 6)] >> (r & 63) & 1) * M.orb[r];
    });
    u64 n = 0;
    for (u64 x : acc) n += 4 * x;  // a bit stands for C and its complement, FB and its complement
    CHECK(n == 143840297360ull, "the table holds %llu start states", n);
    printf("table by columns: 143840297360 start states within 8, as in the log of stage2z  [%.0fs, %.2f GB]\n", el(), footprint() / 1e9);
  }
  {  // planted pairings: everything reached except the legal labellings of three random pairings
    mt19937_64 rng(3);
    for (int z = 0; z < 6; z++) {
      vector<u64> bm(1 << 18, ~0ull);
      set<set<pair<int, int>>> want, got;
      const int p = z & 1;
      for (int i = 0; i < 3; i++) {
        Pairing r;
        for (int j = 0; j < 24; j++) r[j] = j;
        shuffle(r.begin(), r.end(), rng);
        for (u32 W : legal(r, p)) bm[W >> 6] &= ~(1ull << (W & 63));
        want.insert(pairsOf(r));
      }
      Order o = lowFirst(LOW);
      if (z > 2) shuffle(o.begin(), o.end(), rng);
      Enum X(bm, p, o.data());
      for (u32 x : B)
        for (int c = 0; c < 2; c++) X.root(x, c);
      for (auto& r : X.out) got.insert(pairsOf(r));
      CHECK(got.size() == X.out.size(), "a planted pairing is found twice");
      for (auto& w : want) CHECK(got.count(w), "a planted pairing is not found");
    }
    printf("planted pairings: all found, each once  [%.0fs]\n", el());
  }

  vector<int> jobs;
  if (!strcmp(av[2], "case")) jobs.push_back(atoi(av[3]));
  else
    for (int n = atoi(av[2]); n < (int)P.v.size(); n += atoi(av[3])) jobs.push_back(n);
  for (int n : jobs) CHECK(n >= 0 && n < (int)P.v.size(), "case %d", n);
  const string tmp = string(av[1]) + ".tmp";
  FILE* out = fopen(tmp.c_str(), "w");
  CHECK(out, "cannot write %s", tmp.c_str());
  u64 total = 0, badJobs = 0, allNodes = 0;
  auto record = [&](int n, vector<Pairing>& v, u64 nodes, u64 nr, double sec) {
    const Case& k = P.v[n];
    const vector<Ending> G = P.endings(M, C, k);
    sort(v.begin(), v.end());
    set<set<pair<int, int>>> all;
    for (auto& r : v) CHECK(all.insert(pairsOf(r)).second, "a pairing is listed twice");
    if (!v.empty())
      par(
          v.size(),
          [&](size_t a, size_t b, int) {
            for (size_t i = a; i < b; i++)
              for (u32 W : legal(v[i], k.p))
                for (auto& e : G) CHECK(!L.R(e.w(W), e.q, e.p), "an ending is within 8");
          },
          8);
    int sym = 0;  // symmetries that keep the case: the list must be closed under them
    if (!v.empty())
      for (int s = 0; s < 48; s++) {
        const u32 q = turned(SYM[s].x, k.Q), b = turned(SYM[s].x, k.B), c = turned(SYM[s].x, k.C);
        if (q != k.Q || (b != k.B && b != (k.Q ^ k.B)) || (c != k.C && c != (ALL ^ k.Q ^ k.C))) continue;
        sym++;
        for (auto& r : v) {
          Pairing o;
          for (int i = 0; i < 24; i++) o[i] = SYM[s].w[r[i]];
          CHECK(all.count(pairsOf(o)), "the list of case %d is not closed under a symmetry", n);
        }
      }
    for (auto& r : v) {
      fprintf(out, "%d  %u %u %u %d ", n, k.C, k.B, k.Q, k.p);
      for (u8 x : r) fprintf(out, " %d", x);
      fprintf(out, "\n");
    }
    total += v.size();
    badJobs += !v.empty();
    allNodes += nodes;
    if (!v.empty() || jobs.size() == 1)
      printf("  case %d (C %06x B %06x Q %06x p %d): %.4f%% of the labellings reached, %zu bad pairings, closed under %d symmetries  "
             "(%.3g nodes, %.1f s)\n",
             n, k.C, k.B, k.Q, k.p, 100.0 * nr / M.sets.size(), v.size(), sym, (double)nodes, sec);
  };
  // short searches: one per thread
  const u64 LONG = 3000000;  // estimated nodes
  vector<int> hard;
  mutex mu;
  atomic<size_t> done(0);
  double nextT = el() + 60;
  if (jobs.size() == 1) hard = jobs;
  else
    par(
        jobs.size(),
        [&](size_t a, size_t b, int) {
          vector<u64> bm;
          for (size_t j = a; j < b; j++) {
            const Case& k = P.v[jobs[j]];
            const double t0 = el();
            const vector<Ending> G = P.endings(M, C, k);
            L.reached1(G, bm);
            mt19937 g(seed + j);
            Order o = lowFirst(G[0].back(LOW)), best = o;
            const vector<u32> smp = sampleOf(B, 200, g);
            u64 least = ~0ull;
            for (int z = 0; z < (seed == 7 ? 4 : 6); z++) {
              if (z) shuffle(o.begin(), o.end(), g);
              if (seed != 7 && !z) continue;  // other seeds: random orders only
              const u64 c = costOf(smp, bm, k.p, o, least);
              if (c < least) {
                least = c;
                best = o;
              }
            }
            Enum X(bm, k.p, best.data());
            X.budget = 4 * LONG;
            if (least * B.size() / smp.size() > LONG) X.nodes = X.budget + 1;
            for (size_t i = 0; i < B.size() && X.nodes <= X.budget; i++)
              for (int c = 0; c < 2; c++) X.root(B[i], c);
            u64 nr = 0;
            for (u64 x : bm) nr += __builtin_popcountll(x);
            lock_guard<mutex> l(mu);
            done++;
            if (X.nodes > X.budget) hard.push_back(jobs[j]);
            else record(jobs[j], X.out, X.nodes, nr, el() - t0);
            if (el() > nextT) {
              nextT = el() + 60;
              printf("  %zu of %zu searches, %zu of them set aside; %llu bad pairings in %llu searches  [%.0fs, %.2f GB]\n", (size_t)done,
                     jobs.size(), hard.size(), total, badJobs, el(), footprint() / 1e9);
            }
          }
        },
        1);
  // long searches: all threads on one search
  if (jobs.size() > 1) printf("  %zu searches, %zu of them set aside for all threads  [%.0fs]\n", jobs.size(), hard.size(), el());
  sort(hard.begin(), hard.end());
  double longest = 0;
  for (size_t j = 0; j < hard.size(); j++) {
    const Case& k = P.v[hard[j]];
    const double t0 = el();
    vector<u64> bm, b2;
    const vector<Ending> G = P.endings(M, C, k);
    const u64 nr = L.reached(G, bm);
    L.reached1(G, b2);
    CHECK(bm == b2, "two ways to find the reached labellings differ");
    mt19937 g(seed + 31 * j);
    Order o = lowFirst(G[0].back(LOW));
    if (seed != 7) shuffle(o.begin(), o.end(), g);
    const double est = (double)costOf(sampleOf(B, 300, g), bm, k.p, o, ~0ull) * B.size() / 300;
    if (est > 2e7) o = climb(B, bm, k.p, seed + 77 * j, o, 400, min(20.0, est * 1.2e-6 / T * 0.15));
    atomic<u64> nodes(0);
    vector<Pairing> v;
    par(
        B.size(),
        [&](size_t a, size_t b, int) {
          Enum X(bm, k.p, o.data());
          for (size_t i = a; i < b; i++)
            for (int c = 0; c < 2; c++) X.root(B[i], c);
          nodes += X.nodes;
          lock_guard<mutex> l(mu);
          v.insert(v.end(), X.out.begin(), X.out.end());
        },
        128);
    record(hard[j], v, nodes, nr, el() - t0);
    longest = max(longest, el() - t0);
    if (el() > nextT) {
      nextT = el() + 60;
      printf("  %zu of %zu long searches; %llu bad pairings in %llu searches  [%.0fs, %.2f GB]\n", j + 1, hard.size(), total, badJobs, el(),
             footprint() / 1e9);
    }
  }
  printf("  longest search %.1f s\n", longest);
  CHECK(!fclose(out) && !rename(tmp.c_str(), av[1]), "cannot write %s", av[1]);
  printf("RESULT bad12: %zu searches, %llu with bad pairings, %llu bad pairings in all; %.3g nodes  [%.0fs, peak %.2f GB]\n", jobs.size(), badJobs,
         total, (double)allNodes, el(), peakMem / 1e9);
}
