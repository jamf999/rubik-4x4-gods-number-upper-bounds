// search.cpp -- exact distances in the merged stage 3 of the 4x4x4: all layer counts and the maximum.
//
//   search <metric 0 SSTM | 1 OBTM | 2 BTM> <A> <L> [key=value ...]
//     comp=1   also use R L', R' L, U D', U' D      dir=...  folder for journal and lists     threads=10   cap=6.8 (GB)   reserve=5 (GB of disk)
//     only=1,2,3   treat these classes only (test)   bfsx=N   go on with the plain layers to depth N and compare (test)   stop=N   stop after N blocks
//     mode=axes|cover   see step 3     fmt=0|1   storage of S_A (default: 1 for the big ones)   batch=32   rows per step of the breadth-first search
//     elim=G   mode=cover: treat the left-over states whenever their lists take more than G GB (default: once, at the end)
//
// Method (rows = centre configurations, see blocks.h).
//  1. S_A = all states within A moves, by breadth-first search over rows; one representative row per class, kept in memory as S_(A-1) and
//     the layer A.  S_(A+j)(x) = S_(A-1)(x) u all w^-1 (layer A)(w x), |w| <= j: a state at depth A+i, 0 <= i <= j, is i moves from layer A.
//  2. For every block of rows under the U/D moves: S_(L-2) of its rows by literal pushes from S_A, S_(L-1) = (words that begin with a U/D move:
//     dense union inside the block) + (all other words: literal pushes), then the dense union once more.  This gives the states within L that
//     have a solution of <= L moves beginning with a U/D move, or of <= L-1 moves.  Its complement is kept; it is computed for both rows that a
//     class has under the symmetries that keep the axes, i.e. for "first move on U/D" and for "first move on R/L"; the second time the
//     two complements are intersected.
//  3. mode=axes: the same for the blocks under the F/B moves (each one runs as soon as its classes have both other tests); what is left is
//     U_L = the states at distance > L.  No first move is missing.
//     mode=cover (default if L - A = 4): only a cheap set of U/D blocks is done, so that every class has at least one of its two axis tests.
//     The states left over are then tested one by one: such a state is in U_L exactly if no word of at most two moves takes it into S_(L-2).
//     For this the rows of S_(L-2) of all classes are made again by literal pushes, a few at a time.
//  4. U_(d+1) = states of U_d with all neighbours in U_d, until it is empty.
// Every union uses whole sets S_d, so the counts are exact; nothing is sampled.
#include <fcntl.h>
#include <dirent.h>
#include <cmath>
#include "blocks.h"

struct Store {  // S_d: canonical matchings of every class, P block by P block
  u8* base = nullptr;
  size_t cap = 0;
  std::atomic<size_t> used{0};
  int fmt = 0;  // 0: u16 count, u16 numbers.  1: short form, see encBlock
  vector<size_t> off;
  vector<u64> n;
  void open(size_t c, int f) {
    if (base) munmap(base, cap);
    cap = c;
    fmt = f;
    base = (u8*)mmap(nullptr, cap, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE | MAP_NORESERVE, -1, 0);
    CHECK(base != MAP_FAILED, "mmap store");
    used = 0;
    off.assign(2520, 0);
    n.assign(2520, 0);
  }
  void close() {
    if (base) munmap(base, cap);
    base = nullptr;
  }
  void take(Store& o) {  // moves the contents
    close();
    base = o.base;
    cap = o.cap;
    fmt = o.fmt;
    used = (size_t)o.used;
    off = o.off;
    n = o.n;
    o.base = nullptr;
  }
  u64 total() const {
    u64 t = 0;
    for (u64 x : n) t += x;
    return t;
  }
};
static inline u8* encBlock(u8* p, int fmt, const u16* in, int n) {
  if (fmt == 0 || n > 254) {
    if (fmt) *p++ = 255;
    u16 c = n;
    memcpy(p, &c, 2);
    memcpy(p + 2, in, 2 * (size_t)n);
    return p + 2 + 2 * (size_t)n;
  }
  // format 1: n, then a string of n + 27 bits whose i-th one is at place (high part of in[i]) + i, then the n low bytes
  *p++ = n;
  if (!n) return p;
  int len = (n + 27 + 7) / 8;
  memset(p, 0, len);
  for (int i = 0; i < n; i++) {
    int b = (in[i] >> 8) + i;
    p[b >> 3] |= 1 << (b & 7);
  }
  p += len;
  for (int i = 0; i < n; i++) *p++ = in[i];
  return p;
}
static inline int decBlock(const u8*& p, u16* out) {  // format 1
  int n = *p++;
  if (!n) return 0;
  if (n == 255) {
    u16 c;
    memcpy(&c, p, 2);
    memcpy(out, p + 2, 2 * (size_t)c);
    p += 2 + 2 * (size_t)c;
    return c;
  }
  const u8 *h = p, *lo = p + (n + 27 + 7) / 8;
  for (int i = 0, base = 0; i < n; base += 56, h += 7) {
    u64 w;
    memcpy(&w, h, 8);
    w &= (1ull << 56) - 1;
    int left = n + 27 - base;
    if (left < 56) w &= (1ull << left) - 1;
    for (; w; w &= w - 1, i++) out[i] = (u16)((__builtin_ctzll(w) + base - i) << 8 | lo[i]);
  }
  p = lo + n;
  return n;
}
static void pushList(Th& h, const Store& S, int k) {
  const u8* p = S.base + S.off[k];
  int nk = 0;
  for (int P = 0; P < NP; P++) {
    int n;
    const u16* in;
    if (S.fmt == 0) {
      n = *(const u16*)p;
      in = (const u16*)(p + 2);
      p += 2 + 2 * n;
    } else {
      n = decBlock(p, h.in);
      in = h.in;
    }
    if (!n) continue;
    keysOf(h.K, P, in, n, h.key + nk);
    nk += n;
    if (nk >= 512) {
      emit(*h.st, h.key, nk);
      nk = 0;
    }
  }
  emit(*h.st, h.key, nk);
}

struct Task {
  int row;  // index into the list of bitmaps
  int k;
  Tr t;
  const Store* src;
};
static u64 PUSHED = 0;  // matchings pushed so far (statistics)
static void pushTasks(const vector<Task>& T, const vector<u64*>& bm, int sys) {
  if (T.empty()) return;
  for (auto& t : T) PUSHED += t.src->n[t.k];
  CHECK(bm.size() < (size_t)MAXROWS, "too many rows");
  std::atomic<size_t> nx(0);
  POOL.run([&](int id) {
    Th& h = TH[id];
    int cur = -1;
    for (size_t i; (i = nx++) < T.size();) {
      if (T[i].row != cur) {
        cur = T[i].row;
        h.st->target(bm[cur], cur);
      }
      buildKer(h.K, T[i].t, 0, sys);
      pushList(h, *T[i].src, T[i].k);
    }
    h.st->finish();
  });
}
static void addTasks(const Space& S, vector<Task>& T, int row, const vector<Key>& ks, const Store& src) {
  for (auto& q : ks)
    for (int s : S.C[q.k].st) T.push_back(Task{row, (int)q.k, composeT(q.tr(), S.M.sym[s].t), &src});
}

// ---- canonical matchings under a list of symmetries
static int loadStab(Th& h, const Space& S, const vector<int>& st) {  // kernels 1..n-1 = the elements that are not the identity on pi
  int n = 1;
  for (int s : st)
    if (!(S.M.sym[s].t == IDT)) {
      CHECK(n < 17, "stabiliser");
      buildKer(h.ks[n++], S.M.sym[s].t, 0, 0);
    }
  CHECK(n == (int)st.size(), "a stabiliser element acts trivially on pi");
  return n;
}
static int canonFilter(Th& h, int ns, int P, u16* in, int n, u8* fix) {  // keeps the smallest member of every orbit; fix = size of its stabiliser
  if (fix) memset(fix, 1, n);
  if (ns == 1 || !n) return n;
  static thread_local u64 key[NIN + 8];
  static thread_local u8 ok[NIN];
  memset(ok, 1, n);
  u32 b = (u32)P * NIN;
  for (int j = 1; j < ns; j++) {
    keysOf(h.ks[j], P, in, n, key);
    for (int i = 0; i < n; i++) {
      u32 a = addrOfKey(key[i]), me = b + in[i];
      ok[i] &= a >= me;
      if (fix) fix[i] += a == me;
    }
  }
  int m = 0;
  for (int i = 0; i < n; i++)
    if (ok[i]) {
      in[m] = in[i];
      if (fix) fix[m] = fix[i];
      m++;
    }
  return m;
}
// old: leave out the matchings of this store (S_(d-1), format 0), i.e. store only the outermost layer
static void storeRow(Th& h, Store& D, const Space& S, int k, const u64* bm, u64 cnt, const Store* old) {
  static thread_local vector<u8> tmp;
  size_t bound = 2 * cnt + 41ull * NP + 64;
  if (tmp.size() < bound) tmp.resize(bound);
  int ns = loadStab(h, S, S.C[k].st);
  u8* p = tmp.data();
  u64 n = 0;
  const u8* q = old ? old->base + old->off[k] : nullptr;
  if (old) CHECK(old->fmt == 0, "format of the previous ball");
  for (int P = 0; P < NP; P++) {
    int c = canonFilter(h, ns, P, h.in, listBlock(bm + (size_t)P * WPP, h.in, 0), nullptr);
    if (old) {
      int o = *(const u16*)q, m = 0, j = 0;
      const u16* ol = (const u16*)(q + 2);
      q += 2 + 2 * o;
      for (int i = 0; i < c; i++) {
        if (j < o && ol[j] == h.in[i]) j++;
        else h.in[m++] = h.in[i];
      }
      CHECK(j == o, "S_(d-1) is not contained in S_d");
      c = m;
    }
    p = encBlock(p, D.fmt, h.in, c);
    n += c;
  }
  size_t len = p - tmp.data(), o = D.used.fetch_add((len + 63) / 64 * 64);
  CHECK(o + len + 64 <= D.cap, "store is full");
  memcpy(D.base + o, tmp.data(), len);
  D.off[k] = o;
  D.n[k] = n;
}

// ---------------------------------------------------------------- context
struct Ctx {
  Model& M;
  Space& S;
  int met, comp, A, L, H, stop = 0, fmt = -1, batch = 32;
  double reserve = 5, elim = 1e9;
  string dir;
  Store SA, SB;                 // the states at depth exactly A, and S_(A-1)
  vector<vector<u64>> cnt;  // cnt[d][k] = |S_d(c*_k)|, from the breadth-first search
  vector<char> want;
  FILE* jr = nullptr;
  string pend;                              // journal text of the block in work
  std::map<int, int> views;                 // class -> number of finished axis tests (0..2)
  std::map<int, std::array<u64, 2>> fin;    // class -> canonical and full size of U_L
  std::map<int, vector<vector<u64>>> cc;    // class -> counts |S_(A+1)|.. seen in the passes
  std::set<std::pair<int, int>> doneB;
  bool cover = false;
  std::map<int, int> need;                  // cover mode: axis tests planned for a class
  std::map<std::pair<int, int>, int> probe;  // (class, number) -> distance found so far (0: more than L - 1)
  Ctx(Model& m, Space& s) : M(m), S(s), want(2520, 1) {}
  u64 tag(int type, int k) const { return ((((u64)met * 2 + comp) * 64 + A) * 64 + L) * 1000003ull * 4096 + type * 4096ull * 7 + k; }
  string file(const char* t, int k) const {
    char b[64];
    snprintf(b, sizeof b, "/%s_%04d.bin", t, k);
    return dir + b;
  }
  void note(const char* f, ...) {
    char b[512];
    va_list a;
    va_start(a, f);
    vsnprintf(b, sizeof b, f, a);
    va_end(a);
    pend += b;
  }
  void apply(const string& s) {  // one committed journal line
    char t;
    int k, j;
    unsigned long long a, b;
    if (sscanf(s.c_str(), "V %d %d %llu", &k, &j, &a) == 3) views[k]++;
    else if (sscanf(s.c_str(), "U %d %llu %llu", &k, &a, &b) == 3) fin[k] = {a, b};
    else if (s[0] == 'C') {
      vector<u64> v;
      int ax, n = 0;
      CHECK(sscanf(s.c_str(), "C %d %d%n", &ax, &k, &n) == 2, "journal line %s", s.c_str());
      const char* p = s.c_str() + n;
      int m;
      while (sscanf(p, " %llu%n", &a, &m) == 1) {
        v.push_back(a);
        p += m;
      }
      cc[k].push_back(v);
    } else if (sscanf(s.c_str(), "P %d %d %llu", &k, &j, &a) == 3) probe[{k, j}] = a;
    else if (sscanf(s.c_str(), "B %d %d", &j, &k) == 2) doneB.insert({j, k});
    (void)t;
  }
  void openJournal() {
    string p = dir + "/journal.txt";
    if (FILE* f = fopen(p.c_str(), "r")) {
      char b[1024];
      vector<string> v;
      size_t good = 0;
      while (fgets(b, sizeof b, f)) {
        size_t l = strlen(b);
        if (!l || b[l - 1] != '\n') break;
        v.push_back(b);
        if (b[0] == 'B') {
          for (auto& s : v) apply(s);
          good += v.size();
          v.clear();
        }
      }
      fclose(f);
      printf("journal: %zu lines, %zu blocks done before, %zu lines of an unfinished block ignored\n", good, doneB.size(), v.size());
    }
    jr = fopen(p.c_str(), "a");
    CHECK(jr, "journal");
    fprintf(jr, "\n");
  }
  void commit(int pass, int b, double s) {
    char t[64];
    snprintf(t, sizeof t, "B %d %d %.1f\n", pass, b, s);
    string all = pend + t;
    CHECK(fwrite(all.data(), 1, all.size(), jr) == all.size() && !fflush(jr) && !fsync(fileno(jr)), "journal write");
    size_t i = 0;
    while (i < all.size()) {
      size_t e = all.find('\n', i);
      apply(all.substr(i, e - i));
      i = e + 1;
    }
    pend.clear();
  }
  void diskCheck() {
    double f = diskFreeGB(dir.c_str());
    if (f < reserve) {
      printf("STOP: only %.1f GB of disk left (reserve %.1f); finished blocks are in the journal, run again to go on\n", f, reserve);
      fflush(stdout);
      _exit(2);
    }
  }
};

// ---------------------------------------------------------------- step 1: S_A
static void bfs(Ctx& X, int deep) {
  Space& S = X.S;
  Store cur;
  cur.open(1ull << 33, 0);
  double t0 = nowS();

  {  // depth 0: the four goals are one orbit of rows; pi = identity
    int k0 = S.clsOf[X.M.goals[0]];
    u32 id = slowRank(idP(), 0);
    for (int k = 0; k < 2520; k++) {
      u8* p = cur.base + cur.used;
      cur.off[k] = cur.used;
      u8* q = p;
      for (int P = 0; P < NP; P++) {
        u16 in = id % NIN;
        bool here = k == k0 && P == (int)(id / NIN);
        q = encBlock(q, 0, &in, here);
      }
      cur.n[k] = k == k0;
      cur.used += (q - p + 63) / 64 * 64;
    }
    for (u32 g : X.M.goals) CHECK(S.clsOf[g] == k0 && applyT(invertT(X.M.sym[S.symOf[g]].t), idP()) == idP(), "goals");
    for (int s : S.C[k0].st) CHECK(applyT(X.M.sym[s].t, idP()) == idP(), "goal is not fixed by the stabiliser");
    X.cnt.assign(1, vector<u64>(2520, 0));
    X.cnt[0][k0] = 1;
  }
  vector<vector<Key>> k1(2520);
  POOL.each(2520, 8, [&](int, size_t k) {
    for (auto& q : S.expand({Space::Node{S.C[k].rep, IDT}}, 1)) k1[k].push_back(q);
    std::sort(k1[k].begin(), k1[k].end());
  });
  auto show = [&](int d) {
    u64 a = 0, b = 0;
    for (int k = 0; k < 2520; k++) {
      a += X.cnt[d][k] * S.C[k].orbit;
      if (d) b += X.cnt[d - 1][k] * S.C[k].orbit;
    }
    printf("layer %2d: %18llu   (S_%d %llu, stored %llu, %.2f GB)  %.1f s\n", d, a - b, d, a, cur.total(), cur.used / 1e9, nowS() - t0);
    fflush(stdout);
  };
  show(0);
  const int BR = X.batch;
  for (int d = 1; d <= deep; d++) {
    Store nx;
    nx.open(1ull << 33, d == X.A && (X.fmt >= 0 ? X.fmt : X.A >= 9 && X.met > 0) ? 1 : 0);
    X.cnt.push_back(vector<u64>(2520, 0));
    for (int k0 = 0; k0 < 2520; k0 += BR) {
      int nr = std::min(BR, 2520 - k0);
      vector<u64*> bm;
      vector<Task> T;
      for (int i = 0; i < nr; i++) {
        bm.push_back(rowBuf(i));
        addTasks(S, T, i, k1[k0 + i], cur);
        if (d == X.A + 1) addTasks(S, T, i, {S.keyAt(Space::Node{S.C[k0 + i].rep, IDT})}, X.SB);
      }
      zeroRows(bm);
      pushTasks(T, bm, 0);
      auto c = popRows(bm);
      for (int i = 0; i < nr; i++) X.cnt[d][k0 + i] = c[i];
      if (d < deep || d == X.A) POOL.each(nr, 1, [&](int id, size_t i) { storeRow(TH[id], nx, S, k0 + i, bm[i], c[i], d == X.A ? &cur : nullptr); });
    }
    if (d == X.A) X.SB.take(cur);  // S_(A-1)
    if (d == X.A + 1) X.SA.take(cur);
    cur.take(nx);
    show(d);
  }
  if (deep == X.A) X.SA.take(cur);
  cur.close();
}

// ---------------------------------------------------------------- lists
static RList complementList(Ctx& X, const u64* F, int sys, const Tr& y, const vector<int>& st, u64* Z) {  // clear bits of F, moved by y^-1 to c*, canonical under st
  zeroRows({Z});
  pushDense(Z, 0, F, sys, invertT(y), ~0ull);
  RList L;
  POOL.each(NSEG, 1, [&](int id, size_t s) {
    Th& h = TH[id];
    int ns = loadStab(h, X.S, st);
    vector<u32> v;
    for (u32 P = segP(s); P < segP(s + 1); P++) {
      int n = canonFilter(h, ns, P, h.in, listBlock(Z + (size_t)P * WPP, h.in, 0), nullptr);
      for (int i = 0; i < n; i++) v.push_back(P * NIN + h.in[i]);
    }
    encodeSeg(L.s[s], v.data(), v.size(), s);
  });
  return L;
}
// the members of I (coordinates c*) whose image under y is not marked in F, canonical under st; full = size of the orbits of what is left
static RList filterList(Ctx& X, const RList& I, const u64* F, int sys, const Tr& y, const vector<int>& st, u64& full) {
  RList L;
  std::atomic<u64> fl(0);
  POOL.each(NSEG, 1, [&](int id, size_t s) {
    Th& h = TH[id];
    vector<u32> v(I.s[s].n), o;
    vector<u8> fix(NIN);
    decodeSeg(I.s[s].d.data(), I.s[s].n, I.s[s].r, s, v.data());
    buildKer(h.K, y, 0, sys);
    int ns = 1;
    // loadStab uses kernels 1.., h.K shares its table with kernel 0
    ns = loadStab(h, X.S, st);
    u64 w = 0;
    for (size_t i = 0; i < v.size();) {
      u32 P = v[i] / NIN;
      int n = 0;
      while (i < v.size() && v[i] / NIN == P) h.in[n++] = v[i++] - P * NIN;
      keysOf(h.K, P, h.in, n, h.key);
      int m = 0;
      for (int j = 0; j < n; j++) {
        u32 a = addrOfKey(h.key[j]);
        if (!(F[a >> 6] >> (a & 63) & 1)) h.in[m++] = h.in[j];
      }
      m = canonFilter(h, ns, P, h.in, m, fix.data());
      for (int j = 0; j < m; j++) {
        o.push_back(P * NIN + h.in[j]);
        w += st.size() / fix[j];
      }
    }
    fl += w;
    encodeSeg(L.s[s], o.data(), o.size(), s);
  });
  full = fl;
  return L;
}

static RList canonList(Ctx& X, const RList& I, const vector<int>& st, u64& full) {  // canonical members under st, and the size of their orbits
  RList L;
  std::atomic<u64> fl(0);
  POOL.each(NSEG, 1, [&](int id, size_t s) {
    Th& h = TH[id];
    vector<u32> v(I.s[s].n), o;
    vector<u8> fix(NIN);
    decodeSeg(I.s[s].d.data(), I.s[s].n, I.s[s].r, s, v.data());
    int ns = loadStab(h, X.S, st);
    u64 w = 0;
    for (size_t i = 0; i < v.size();) {
      u32 P = v[i] / NIN;
      int n = 0;
      while (i < v.size() && v[i] / NIN == P) h.in[n++] = v[i++] - P * NIN;
      n = canonFilter(h, ns, P, h.in, n, fix.data());
      for (int j = 0; j < n; j++) {
        o.push_back(P * NIN + h.in[j]);
        w += st.size() / fix[j];
      }
    }
    fl += w;
    encodeSeg(L.s[s], o.data(), o.size(), s);
  });
  full = fl;
  return L;
}

// ---------------------------------------------------------------- steps 2 and 3: one block
struct View {
  int k, j;  // class and axis: j = 0 the axes stay, 1 they are exchanged
  int sym;   // symmetry that maps c*_k to the final row
};
static P12 probePi(int k, int i) {  // reproducible random even matchings
  u64 z = k * 1000ull + i + 777;
  auto rnd = [&] {
    z += 0x9E3779B97F4A7C15ull;
    u64 x = z;
    x = (x ^ x >> 30) * 0xBF58476D1CE4E5B9ull;
    x = (x ^ x >> 27) * 0x94D049BB133111EBull;
    return x ^ x >> 31;
  };
  P12 p = idP();
  for (int a = 11; a > 0; a--) std::swap(p[a], p[rnd() % (a + 1)]);
  if (parityOf(p)) std::swap(p[0], p[1]);
  return p;
}
static const int NPROBE = 4;

static void doBlock(Ctx& X, int ax, int bi, const Blk& b, const std::map<int, vector<View>>& views) {
  Space& S = X.S;
  Model& M = X.M;
  int sys = ax - 1, H = X.H, nb = b.base.size();
  double t0 = nowS(), tL, tD = 0, tR, tC = 0;
  u64 pushed0 = PUSHED, pushedR;
  vector<int> F;  // final rows that are wanted
  for (int f : b.frow)
    if (views.count(f)) F.push_back(f);
  if (F.empty()) return;
  auto nbrs = [&](const std::set<int>& in) {
    std::set<int> o = in;
    for (int i : in)
      for (auto& m : M.moves)
        if (m.ax == ax) o.insert(b.at.at(m.c[b.base[i]]).first);
    return o;
  };
  auto reps = [&](const std::set<int>& in) {
    std::set<int> o;
    for (int i : in) o.insert(b.rep[i]);
    return o;
  };
  std::set<int> n1 = nbrs(std::set<int>(F.begin(), F.end())), r1 = reps(n1);  // rows needed at level L-1
  std::set<int> n2 = nbrs(r1), r2 = reps(n2);                                 // rows needed at level L-2
  vector<u64*> slot(nb), spare;
  for (int i = 0; i < nb; i++) slot[i] = rowBuf(i);
  size_t extra = std::max(r1.size(), F.size());
  for (size_t i = 0; i < extra; i++) spare.push_back(rowBuf(nb + i));
  u64* Z = rowBuf(nb + extra);
  vector<int> R2(r2.begin(), r2.end()), R1(r1.begin(), r1.end());
  vector<Plan> plan(R2.size());
  POOL.each(R2.size(), 1, [&](int, size_t i) { plan[i] = makePlan(S, b.base[R2[i]], ax, H); });
  std::map<int, vector<u64>> level;  // base row -> |S_(A+1)|, |S_(A+2)|, ...
  // probes: a few random states of every wanted class get their distance from the bitmaps (F/B pass)
  struct Probe {
    int k, i, row;
    u32 a;
    string res;
  };
  vector<Probe> pr;
  if (ax == 2)
    for (int f : F)
      for (auto& v : views.at(f))
        for (int i = 0; i < NPROBE; i++) pr.push_back({v.k, i, f, slowRank(applyT(M.sym[v.sym].t, probePi(v.k, i)), sys), ""});
  if (ax == 1 && X.cover)
    for (int r : R1) {
      int k = S.clsOf[b.base[r]];
      if (!X.probe.count({k, 0}))
        for (int i = 0; i < NPROBE; i++) pr.push_back({k, i, r, slowRank(applyT(M.sym[S.symOf[b.base[r]]].t, probePi(k, i)), sys), ""});
    }
  auto look = [&](int row, const u64* bm, int lev) {
    for (auto& p : pr)
      if (p.row == row && p.res.empty() && (bm[p.a >> 6] >> (p.a & 63) & 1)) p.res = std::to_string(lev);
  };
  // S_(L-2) by literal pushes
  vector<u64*> bm;
  for (int r : R2) bm.push_back(slot[r]);
  zeroRows(bm);
  for (int j = 0; j < H - 2; j++) {
    vector<Task> T;
    for (size_t i = 0; i < R2.size(); i++) {
      addTasks(S, T, i, plan[i].lit[j], X.SA);
      if (!j) addTasks(S, T, i, {S.keyAt(Space::Node{b.base[R2[i]], IDT})}, X.SB);
    }
    pushTasks(T, bm, sys);
    auto c = popRows(bm);
    for (size_t i = 0; i < R2.size(); i++) {
      level[R2[i]].push_back(c[i]);
      look(R2[i], bm[i], X.A + 1 + j);
    }
  }
  tL = nowS();
  auto derive = [&](const std::set<int>& need) {
    double t = nowS();
    for (int i : need)
      if (b.rep[i] != i) imageRow(slot[i], sys, slot[b.rep[i]], sys, M.sym[b.repSym[i]].t, level[b.rep[i]].back());
    tD += nowS() - t;
  };
  auto unite = [&](const vector<int>& rows, const vector<u64*>& dst) {  // dst = row + images of its neighbours along the axis
    double t = nowS();
    vector<DJob> J(rows.size());
    for (size_t i = 0; i < rows.size(); i++) {
      copyRow(dst[i], slot[rows[i]]);
      J[i].dst = dst[i];
      u32 x = b.base[rows[i]];
      std::set<std::pair<int, Tr>> ops;
      for (size_t m = 0; m < M.moves.size(); m++)
        if (M.moves[m].ax == ax) {
          auto w = b.at.at(M.moves[m].c[x]);
          ops.insert({w.first, composeT(S.minv[m], M.sym[w.second].t)});
        }
      for (auto& o : ops) {
        J[i].ops.emplace_back();
        makeOp(J[i].ops.back(), slot[o.first], o.second, sys);
      }
    }
    runDense(J);
    tC += nowS() - t;
  };
  derive(n2);
  // S_(L-1)
  vector<u64*> N(spare.begin(), spare.begin() + R1.size());
  unite(R1, N);
  double t1 = nowS();
  {
    vector<Task> T;
    for (size_t i = 0; i < R1.size(); i++) {
      int q = std::find(R2.begin(), R2.end(), R1[i]) - R2.begin();
      addTasks(S, T, i, plan[q].rest, X.SA);
    }
    pushedR = PUSHED;
    pushTasks(T, N, sys);
    pushedR = PUSHED - pushedR;
  }
  tR = nowS() - t1;
  double t2 = nowS();
  for (size_t i = 0; i < R1.size(); i++) {  // close under the stabiliser of the row
    for (int s : doublingChain(S, S.stab(b.base[R1[i]]), sys)) {
      const Tr& T = M.sym[s].t;
      if (structured(T, sys)) {
        vector<DJob> J(1);
        J[0].dst = N[i];
        J[0].ops.resize(1);
        makeOp(J[0].ops[0], N[i], T, sys);
        runDense(J);
      } else {
        u64 c = popRows({N[i]})[0];
        bool co = c > NPI / 2;
        zeroRows({Z});
        pushDense(Z, sys, N[i], sys, T, co ? ~0ull : 0);
        POOL.each(64, 1, [&](int, size_t q) {
          for (size_t w = ROWW * q / 64; w < ROWW * (q + 1) / 64; w++) N[i][w] |= co ? ~Z[w] : Z[w];
        });
      }
    }
  }
  auto c = popRows(N);
  for (size_t i = 0; i < R1.size(); i++) {
    level[R1[i]].push_back(c[i]);
    look(R1[i], N[i], X.L - 1);
    string s;
    for (u64 v : level[R1[i]]) s += " " + std::to_string(v);
    X.note("C %d %d%s\n", ax, S.clsOf[b.base[R1[i]]], s.c_str());
    if (ax == 1)
      for (auto& p : pr)
        if (p.row == R1[i]) X.note("P %d %d %d\n", p.k, p.i, p.res.empty() ? 0 : atoi(p.res.c_str()));
    std::swap(slot[R1[i]], spare[i]);
  }
  double t3 = nowS();
  derive(n1);
  vector<u64*> E(spare.begin(), spare.begin() + F.size());
  unite(F, E);
  auto cf = popRows(E);
  double t4 = nowS();
  // the axis tests
  std::map<int, RList> mem;
  std::map<int, int> togo;  // axis tests of each class still to come in this block
  for (int f : F)
    for (auto& v : views.at(f)) togo[v.k]++;
  vector<string> drop;
  u64 inN = 0, outN = 0;
  for (size_t i = 0; i < F.size(); i++) {
    if (ax == 2) look(F[i], E[i], X.L);
    for (auto& v : views.at(F[i])) {
      const Tr& y = M.sym[v.sym].t;
      const Cls& C = S.C[v.k];
      if (ax == 1) {
        X.note("V %d %d %llu\n", v.k, v.j, NPI - cf[i]);
        int before = (X.views.count(v.k) ? X.views[v.k] : 0) + mem.count(v.k);
        CHECK(before < 2, "class %d has more than two axis tests", v.k);
        togo[v.k]--;
        if (!before) {
          RList I = complementList(X, E[i], sys, y, C.keep, Z);
          inN += I.count();
          if (togo[v.k]) mem[v.k] = std::move(I);
          else writeList(X.file("a", v.k), I, X.tag(1, v.k));
        } else {
          RList I;
          if (mem.count(v.k)) I = std::move(mem[v.k]), mem.erase(v.k);
          else {
            readList(X.file("a", v.k), I, X.tag(1, v.k));
            drop.push_back(X.file("a", v.k));
          }
          u64 full;
          RList O = filterList(X, I, E[i], sys, y, C.st, full);
          outN += O.count();
          writeList(X.file("s", v.k), O, X.tag(2, v.k));
        }
      } else {
        RList I;
        readList(X.file("s", v.k), I, X.tag(2, v.k));
        drop.push_back(X.file("s", v.k));
        u64 full;
        RList O = filterList(X, I, E[i], sys, y, C.st, full);
        inN += I.count();
        outN += O.count();
        writeList(X.file("u", v.k), O, X.tag(3, v.k));
        X.note("U %d %llu %llu\n", v.k, O.count(), full);
        for (auto& p : pr) {
          if (p.k != v.k) continue;
          if (p.res.empty()) {  // not covered from the F/B side: is it in U_L?
            u32 best = ~0u;
            for (int s : C.st) best = std::min(best, slowRank(applyT(M.sym[s].t, probePi(p.k, p.i)), 0));
            bool in = false;
            for (int s = 0; s < NSEG; s++)
              if (best / NIN >= segP(s) && best / NIN < segP(s + 1)) {
                vector<u32> w(O.s[s].n);
                decodeSeg(O.s[s].d.data(), O.s[s].n, O.s[s].r, s, w.data());
                in = std::binary_search(w.begin(), w.end(), best);
              }
            p.res = in ? ">" + std::to_string(X.L) : std::to_string(X.L);
          }
          string t;
          for (int e : probePi(p.k, p.i)) t += " " + std::to_string(e);
          X.note("T %d %u%s %s\n", p.k, C.rep, t.c_str(), p.res.c_str());
        }
      }
    }
  }
  CHECK(mem.empty(), "a list was left in memory");
  X.commit(ax, bi, nowS() - t0);
  for (auto& f : drop) unlink(f.c_str());
  printf("pass %d block %3d: %2zu rows (%zu/%zu pushed, %zu final)  literal %.1f derive %.1f union %.1f push %.1f close %.1f lists %.1f  = %.1f s; %.2fe9 pushed, %.2fe9/s; %llu in, %llu out; mem %.2f GB, disk %.1f GB\n", ax, bi,
         b.rows.size(), R2.size(), R1.size(), F.size(), tL - t0, tD, tC, tR, t3 - t2, nowS() - t4, nowS() - t0, (PUSHED - pushed0) / 1e9, pushedR / 1e9 / tR, inN, outN, footGB(), diskFreeGB(X.dir.c_str()));
  fflush(stdout);
  X.diskCheck();
}

struct Pass {  // all blocks under the moves of one axis
  int ax;
  vector<Blk> B;
  vector<std::map<int, vector<View>>> V;          // block -> final row -> the classes it serves
  vector<vector<std::pair<int, double>>> w;       // block -> (class, 1 / size of the stabiliser that keeps the axes) for each axis test
};

// Order of the U/D blocks that keeps the lists on disk small.  A class has a large list after its first axis test and a small one after the
// second; if the F/B blocks are given (Q), the list shrinks once more when all classes of the F/B block have both tests.  Many greedy trials.
// The three sizes per class are only an estimate (10 %, 2.6 % and 1.3 % of the states left); the order has no influence on the results.
static vector<int> orderBlocks(const Pass& P, const Pass* Q, const Space& S) {
  const double GA = 0.0140, GS = 0.0052, GU = 0.0030;  // GB for a class without symmetry
  int n = P.w.size();
  vector<vector<std::pair<int, int>>> at(n);  // block -> (class, number of axis tests)
  vector<int> total(2520, 0), qb(2520, -1), qn;
  for (int i = 0; i < n; i++) {
    std::map<int, int> c;
    for (auto& p : P.w[i]) c[p.first]++, total[p.first]++;
    at[i].assign(c.begin(), c.end());
  }
  if (Q) {
    qn.assign(Q->B.size(), 0);
    for (size_t i = 0; i < Q->B.size(); i++)
      for (auto& f : Q->V[i])
        for (auto& v : f.second) qb[v.k] = i, qn[i]++;
  }
  vector<double> ga(2520), gs(2520), gu(2520), qd(qn.size(), 0);  // qd = what an F/B block frees
  for (int k = 0; k < 2520; k++) {
    ga[k] = GA / S.C[k].keep.size();
    gs[k] = Q ? GS / S.C[k].st.size() : 0;
    gu[k] = Q ? GU / S.C[k].st.size() : 0;
    if (Q && qb[k] >= 0) qd[qb[k]] += gs[k] - gu[k];
  }
  std::mutex mu;
  std::atomic<int> nx(0);
  vector<int> best;
  double bestPeak = 1e18, bestEnd = 0;
  POOL.run([&](int) {
    for (int t; (t = nx++) < 3000;) {
      u64 z = t * 0x9E3779B97F4A7C15ull + 1;
      auto rnd = [&] {
        z ^= z << 13;
        z ^= z >> 7;
        z ^= z << 17;
        return (z >> 11) * 0x1p-53;
      };
      double noise = t % 4 ? 0.004 * rnd() : 0;
      vector<char> used(n, 0);
      vector<int> seen(2520, 0), qo = qn, qc(qn.size(), 0), o, tch;
      double open = 0, peak = 0;
      for (int step = 0; step < n; step++) {
        int pick = -1;
        double bd = 1e18, bs = 1e18;
        for (int i = 0; i < n; i++) {
          if (used[i] || (step == 0 && i != t % n)) continue;
          double d = 0;
          tch.clear();
          for (auto& p : at[i]) {
            int k = p.first;
            if (seen[k] + p.second < total[k]) d += ga[k];
            else {
              d += gs[k] - (seen[k] ? ga[k] : 0);
              if (Q && qb[k] >= 0) {
                if (!qc[qb[k]]++) tch.push_back(qb[k]);
                if (qc[qb[k]] == qo[qb[k]]) d -= qd[qb[k]];
              }
            }
          }
          for (int q : tch) qc[q] = 0;
          double sc = d + noise * rnd();
          if (sc < bs) bs = sc, bd = d, pick = i;
        }
        used[pick] = 1;
        o.push_back(pick);
        for (auto& p : at[pick]) {
          seen[p.first] += p.second;
          if (seen[p.first] == total[p.first] && Q && qb[p.first] >= 0) qo[qb[p.first]]--;
        }
        open += bd;
        peak = std::max(peak, open);
      }
      std::lock_guard<std::mutex> l(mu);
      if (peak < bestPeak - 1e-9 || (peak < bestPeak + 1e-9 && o < best)) bestPeak = peak, bestEnd = open, best = o;
    }
  });
  printf("order of the U/D blocks: lists on disk, rough estimate for A = 10, L = 13 in BTM: peak %.1f GB, end %.1f GB\n", bestPeak, bestEnd);
  return best;
}

// a cheap set of blocks that contains at least one of the two blocks of every class (weighted vertex cover, many greedy trials)
static vector<char> coverBlocks(const vector<double>& w, const vector<std::pair<int, int>>& e) {
  int n = w.size();
  vector<vector<int>> at(n);
  for (size_t i = 0; i < e.size(); i++) {
    at[e[i].first].push_back(i);
    if (e[i].second != e[i].first) at[e[i].second].push_back(i);
  }
  std::atomic<int> nx(0);
  std::mutex mu;
  vector<char> best(n, 1);
  double bw = 0, all = 0;
  for (double x : w) all += x;
  bw = all;
  POOL.run([&](int) {
    for (int t; (t = nx++) < 6000;) {
      u64 z = t * 0x9E3779B97F4A7C15ull + 1;
      auto rnd = [&] {
        z ^= z << 13;
        z ^= z >> 7;
        z ^= z << 17;
        return (z >> 11) * 0x1p-53;
      };
      vector<std::pair<double, int>> o;
      double noise = 0.05 + 0.6 * rnd(), pw = rnd() * 1.2;
      for (int i = 0; i < n; i++) o.push_back({-w[i] / pow((double)at[i].size() + 1, pw) * (1 + noise * (rnd() - 0.5)), i});
      std::sort(o.begin(), o.end());
      vector<char> in(n, 1);
      double c = all;
      auto drop = [&](int i) {
        for (int q : at[i]) {
          int j = e[q].first == i ? e[q].second : e[q].first;
          if (j == i || !in[j]) return false;
        }
        in[i] = 0;
        c -= w[i];
        return true;
      };
      for (auto& q : o)
        if (!at[q.second].empty()) drop(q.second);
        else in[q.second] = 0, c -= w[q.second];
      for (int r = 0; r < 300; r++) {  // put one block back, see whether its neighbours can go
        int i = rnd() * n;
        if (in[i] || at[i].empty()) continue;
        vector<char> old = in;
        double oc = c;
        in[i] = 1;
        c += w[i];
        vector<std::pair<double, int>> nb;
        for (int q : at[i]) {
          int j = e[q].first == i ? e[q].second : e[q].first;
          if (j != i) nb.push_back({-w[j], j});
        }
        std::sort(nb.begin(), nb.end());
        for (auto& q : nb)
          if (in[q.second]) drop(q.second);
        if (c > oc) in = old, c = oc;
      }
      std::lock_guard<std::mutex> l(mu);
      if (c < bw - 1e-6 * all || (c < bw + 1e-6 * all && in < best)) bw = c, best = in;
    }
  });
  int k = 0;
  for (char c : best) k += c;
  printf("cover: %d of %d blocks, %.1f %% of the work of all blocks\n", k, n, 100 * bw / all);
  return best;
}

static Pass makePass(Ctx& X, int ax) {
  Space& S = X.S;
  Pass P;
  P.ax = ax;
  P.B = makeBlocks(S, ax, ax - 1);
  // which final row serves which class
  std::map<u32, std::pair<int, int>> where;
  for (size_t i = 0; i < P.B.size(); i++)
    for (int f : P.B[i].frow) where[P.B[i].base[f]] = {(int)i, f};
  P.V.resize(P.B.size());
  P.w.resize(P.B.size());
  for (int k = 0; k < 2520; k++) {
    if (!X.want[k]) continue;
    int got[2] = {0, 0};
    for (int i = 0; i < 64; i++) {
      int j = ax == 1 && X.M.sym[i].swapAxes;
      if (got[j]) continue;
      auto it = where.find(X.M.sym[i].c[S.C[k].rep]);
      if (it == where.end()) continue;
      got[j] = 1;
      P.V[it->second.first][it->second.second].push_back(View{k, j, i});
      P.w[it->second.first].push_back({k, 1.0 / S.C[k].keep.size()});
    }
    CHECK(got[0] && (ax == 2 || got[1]), "class %d has no final row", k);
  }
  return P;
}

// mode=cover: keeps only a cheap set of U/D blocks
static void coverPass(Ctx& X, Pass& P) {
  Space& S = X.S;
  string cf = X.dir + "/cover.txt";
  vector<char> in(P.B.size(), 0);
  if (FILE* f = fopen(cf.c_str(), "r")) {  // a run that goes on keeps its choice
    int i;
    while (fscanf(f, "%d", &i) == 1) in.at(i) = 1;
    fclose(f);
  } else {
    vector<double> cost(P.B.size(), 0);
    vector<std::pair<int, int>> jobs;
    for (size_t i = 0; i < P.B.size(); i++)
      for (int r : P.B[i].srep) jobs.push_back({(int)i, r});
    std::mutex mu;
    POOL.each(jobs.size(), 1, [&](int, size_t q) {
      Plan p = makePlan(S, P.B[jobs[q].first].base[jobs[q].second], P.ax, X.H);
      double c = 0;
      p.lit.push_back(p.rest);
      for (auto& l : p.lit)
        for (auto& t : l) c += (double)X.SA.n[t.k] * S.C[t.k].st.size();
      std::lock_guard<std::mutex> l(mu);
      cost[jobs[q].first] += c + 5e7;  // and some fixed work per row
    });
    vector<std::pair<int, int>> e;
    std::map<int, vector<int>> bl;
    for (size_t i = 0; i < P.B.size(); i++)
      for (auto& p : P.w[i]) bl[p.first].push_back(i);
    for (auto& q : bl) {
      CHECK(q.second.size() == 2, "class %d has %zu axis tests", q.first, q.second.size());
      e.push_back({q.second[0], q.second[1]});
    }
    in = coverBlocks(cost, e);
    FILE* g = fopen((cf + ".tmp").c_str(), "w");
    CHECK(g, "cover file");
    for (size_t i = 0; i < P.B.size(); i++)
      if (in[i]) fprintf(g, "%zu\n", i);
    CHECK(!fclose(g) && !rename((cf + ".tmp").c_str(), cf.c_str()), "cover file");
  }
  X.need.clear();
  for (size_t i = 0; i < P.B.size(); i++) {
    if (!in[i]) P.V[i].clear(), P.w[i].clear();
    for (auto& p : P.w[i]) X.need[p.first]++;
  }
  for (int k = 0; k < 2520; k++) CHECK(!X.want[k] || X.need[k] >= 1, "class %d is not covered", k);
}

// The U/D blocks; with Q (mode=axes) every F/B block follows as soon as all its classes have both axis tests, so that the large lists go early.
// In mode=cover the left-over lists are treated as soon as those of the finished classes take more than X.elim GB.
static void eliminate(Ctx& X);
static void runBlocks(Ctx& X, const Pass& P, const Pass* Q) {
  auto todo = [&](const Pass& p, int i) { return !p.V[i].empty() && !X.doneB.count({p.ax, i}); };
  vector<int> order = orderBlocks(P, Q, X.S);
  int left[2] = {0, 0}, n = 0;
  for (int i : order) left[0] += todo(P, i);
  if (Q)
    for (size_t i = 0; i < Q->B.size(); i++) left[1] += todo(*Q, i);
  int all = left[0] + left[1];
  printf("blocks to do: %d under U/D, %d under F/B\n", left[0], left[1]);
  fflush(stdout);
  double t0 = nowS();
  auto one = [&](const Pass& p, int i) {
    doBlock(X, p.ax, i, p.B[i], p.V[i]);
    n++;
    if (n % 20 == 0) printf("-- %d of %d blocks, %.0f s, about %.0f s to go, peak memory %.2f GB\n", n, all, nowS() - t0, (nowS() - t0) / n * (all - n), PEAK);
    if (X.stop && n >= X.stop) {
      printf("stopped after %d blocks\n", n);
      fflush(stdout);
      _exit(0);
    }
  };
  auto ready = [&] {
    if (!Q) return;
    for (size_t i = 0; i < Q->B.size(); i++) {
      if (!todo(*Q, i)) continue;
      bool ok = true;
      for (auto& f : Q->V[i])
        for (auto& v : f.second) ok = ok && X.views.count(v.k) && X.views[v.k] == 2;
      if (ok) one(*Q, i);
    }
  };
  auto leftOver = [&] {
    double g = 0;
    struct stat st;
    for (int k = 0; k < 2520; k++)
      if (X.want[k] && !X.fin.count(k) && X.views.count(k) && X.views[k] == X.need[k] && !stat(X.file(X.need[k] == 2 ? "s" : "a", k).c_str(), &st)) g += st.st_size / 1e9;
    return g;
  };
  ready();
  for (int i : order) {
    if (!todo(P, i)) continue;
    one(P, i);
    ready();
    if (!Q && X.elim < 1e8 && leftOver() > X.elim) eliminate(X);
  }
}

// ---------------------------------------------------------------- step 3, mode=cover: the left-over states against S_(L-2)
static void freeRows(size_t keep) {
  while (ROWS.size() > keep) {
    munmap(ROWS.back(), (ROWB + 65535) / 16384 * 16384);
    ROWS.pop_back();
  }
}
static void eliminate(Ctx& X) {
  Space& S = X.S;
  const int BR = 16;
  freeRows(BR);
  vector<int> todo;
  for (int k = 0; k < 2520; k++)
    if (X.want[k] && !X.fin.count(k) && X.views.count(k) && X.views[k] == X.need[k]) todo.push_back(k);
  auto listFile = [&](int k) { return X.file(X.need[k] == 2 ? "s" : "a", k); };
  // the words of at most two moves, as pairs (class of the end row, transform back)
  vector<vector<std::pair<int, Tr>>> words(2520);
  vector<vector<Key>> lit1(2520), lit2(2520);
  POOL.each(2520, 4, [&](int, size_t k) {
    Space::Node n0{S.C[k].rep, IDT};
    auto k1 = S.expand({n0}, 1), k2 = S.expand({n0}, 2);
    for (auto& q : k2) words[k].push_back({(int)q.k, invertT(q.tr())});
    for (auto& q : k1) lit1[k].push_back(q);
    if (X.H == 4)
      for (auto& q : k2)
        if (!k1.count(q)) lit2[k].push_back(q);
    std::sort(words[k].begin(), words[k].end());
    std::sort(lit1[k].begin(), lit1[k].end());
    std::sort(lit2[k].begin(), lit2[k].end());
  });
  int part = 0;
  while (X.doneB.count({3, part})) part++;
  for (size_t at = 0; at < todo.size(); part++) {
    double t0 = nowS(), budget = std::max(0.3, MEMCAP - 0.75 - footGB()), size = 0;
    vector<int> ks;
    for (; at < todo.size(); at++) {
      struct stat st;
      CHECK(!stat(listFile(todo[at]).c_str(), &st), "list %s is missing", listFile(todo[at]).c_str());
      double g = st.st_size / 1e9 + 1e-5;
      if (!ks.empty() && size + g > budget) break;
      size += g;
      ks.push_back(todo[at]);
    }
    std::map<int, RList> L;
    for (int k : ks) L[k];
    POOL.each(ks.size(), 1, [&](int, size_t i) { readList(listFile(ks[i]), L[ks[i]], X.tag(X.need[ks[i]] == 2 ? 2 : 1, ks[i])); });
    auto total = [&] {
      u64 n = 0;
      for (auto& l : L) n += l.second.count();
      return n;
    };
    printf("part %d: %zu classes, %llu states left over (%.2f GB, budget %.2f GB)\n", part, ks.size(), total(), size, budget);
    fflush(stdout);
    vector<vector<std::pair<int, const Tr*>>> from(2520);  // end class -> (class, transform)
    for (int k : ks)
      for (auto& q : words[k]) from[q.first].push_back({k, &q.second});
    vector<int> zs;
    for (int z = 0; z < 2520; z++)
      if (!from[z].empty()) zs.push_back(z);
    std::atomic<u64> tests(0);
    double tP = 0, tT = 0;
    u64 pushed0 = PUSHED;
    for (size_t z0 = 0; z0 < zs.size(); z0 += BR) {
      double t1 = nowS();
      int nr = std::min<size_t>(BR, zs.size() - z0);
      vector<u64*> Y;
      for (int i = 0; i < nr; i++) Y.push_back(rowBuf(i));
      zeroRows(Y);
      for (int lev = 0; lev < X.H - 2; lev++) {
        vector<Task> T;
        for (int i = 0; i < nr; i++) {
          int z = zs[z0 + i];
          addTasks(S, T, i, lev ? lit2[z] : lit1[z], X.SA);
          if (!lev) addTasks(S, T, i, {S.keyAt(Space::Node{S.C[z].rep, IDT})}, X.SB);
        }
        pushTasks(T, Y, 0);
        auto c = popRows(Y);
        for (int i = 0; i < nr; i++)
          if (X.cc.count(zs[z0 + i])) CHECK(X.cc[zs[z0 + i]][0][lev] == c[i], "class %d: |S_%d| differs from the first evaluation", zs[z0 + i], X.A + 1 + lev);
      }
      double t2 = nowS();
      tP += t2 - t1;
      std::map<int, vector<std::pair<int, const Tr*>>> by;  // class -> (row of the batch, transform)
      for (int i = 0; i < nr; i++)
        for (auto& q : from[zs[z0 + i]]) by[q.first].push_back({i, q.second});
      struct Job {
        RList* l;
        const vector<std::pair<int, const Tr*>>* t;
        int s0, s1;
      };
      vector<Job> J;
      for (auto& q : by) {
        RList& l = L[q.first];
        int c = std::min<u64>(NSEG, std::max<u64>(1, l.count() / 40000));
        for (int i = 0; i < c; i++) J.push_back({&l, &q.second, NSEG * i / c, NSEG * (i + 1) / c});
      }
      POOL.each(J.size(), 1, [&](int id, size_t ji) {
        Th& h = TH[id];
        const Job& j = J[ji];
        static thread_local vector<u32> v, a;
        static thread_local vector<int> cnt;
        v.clear();
        cnt.assign(j.s1 - j.s0, 0);
        size_t n = 0;
        for (int s = j.s0; s < j.s1; s++) {
          v.resize(n + j.l->s[s].n);
          decodeSeg(j.l->s[s].d.data(), j.l->s[s].n, j.l->s[s].r, s, v.data() + n);
          n += j.l->s[s].n;
        }
        u64 nt = 0;
        for (auto& w : *j.t) {
          const u64* y = Y[w.first];
          buildKer(h.K, *w.second, 0, 0);
          nt += n;
          size_t m = 0;
          for (size_t i = 0; i < n;) {  // groups of about 512 states: addresses, prefetch, test
            size_t i0 = i;
            int nk = 0;
            while (i < n && nk < 512) {
              u32 P = v[i] / NIN;
              int c = 0;
              while (i < n && v[i] / NIN == P) h.in[c++] = v[i++] - P * NIN;
              keysOf(h.K, P, h.in, c, h.key + nk);
              nk += c;
            }
            if (a.size() < (size_t)nk) a.resize(nk + NIN);
            for (int q = 0; q < nk; q++) {
              a[q] = addrOfKey(h.key[q]);
              __builtin_prefetch(y + (a[q] >> 6));
            }
            for (int q = 0; q < nk; q++) {
              v[m] = v[i0 + q];
              m += !(y[a[q] >> 6] >> (a[q] & 63) & 1);
            }
          }
          n = m;
        }
        tests += nt;
        size_t i = 0;
        for (int s = j.s0; s < j.s1; s++) {
          size_t e = i;
          u32 hi = segP(s + 1) * NIN;
          while (e < n && v[e] < hi) e++;
          encodeSeg(j.l->s[s], v.data() + i, e - i, s);
          i = e;
        }
      });
      tT += nowS() - t2;
      if (z0 / BR % 16 == 15 || z0 + BR >= zs.size()) {
        printf("   %zu of %zu rows of S_%d, %llu states left, rows %.0f s, tests %.0f s (%.2fe9), footprint %.2f GB\n", std::min(z0 + BR, zs.size()), zs.size(), X.L - 2, total(), tP, tT, tests / 1e9, footGB());
        fflush(stdout);
      }
    }
    vector<string> drop;
    vector<int> order(ks);
    for (int k : order) {
      u64 full;
      RList O = canonList(X, L[k], S.C[k].st, full);
      writeList(X.file("u", k), O, X.tag(3, k));
      X.note("U %d %llu %llu\n", k, O.count(), full);
      drop.push_back(listFile(k));
    }
    X.commit(3, part, nowS() - t0);
    for (auto& f : drop) unlink(f.c_str());
    printf("part %d done, %.0f s, %.2fe9 pushed, %.2fe9 tests\n", part, nowS() - t0, (PUSHED - pushed0) / 1e9, tests / 1e9);
    fflush(stdout);
    X.diskCheck();
  }
}
static void writeProbes(Ctx& X) {  // the random test states with their distances, for plain.cpp
  FILE* f = fopen((X.dir + "/probes.txt").c_str(), "w");
  CHECK(f, "probes.txt");
  std::map<int, RList> L;
  for (auto& p : X.probe) {
    int k = p.first.first, i = p.first.second, d = p.second;
    if (!X.want[k]) continue;
    string res = std::to_string(d);
    P12 pi = probePi(k, i);
    if (!d) {
      if (!L.count(k)) {
        L.clear();
        readList(X.file("u", k), L[k], X.tag(3, k));
      }
      u32 best = ~0u;
      for (int s : X.S.C[k].st) best = std::min(best, slowRank(applyT(X.M.sym[s].t, pi), 0));
      bool in = false;
      for (int s = 0; s < NSEG; s++)
        if (best / NIN >= segP(s) && best / NIN < segP(s + 1)) {
          vector<u32> w(L[k].s[s].n);
          decodeSeg(L[k].s[s].d.data(), L[k].s[s].n, L[k].s[s].r, s, w.data());
          in = std::binary_search(w.begin(), w.end(), best);
        }
      res = in ? ">" + std::to_string(X.L) : std::to_string(X.L);
    }
    fprintf(f, "T %d %u", k, X.S.C[k].rep);
    for (int e : pi) fprintf(f, " %d", e);
    fprintf(f, " %s\n", res.c_str());
  }
  fclose(f);
}

// ---------------------------------------------------------------- step 4: the tail
struct MList {
  FHead h;
  const u8* d[NSEG];
};
static void mapList(const string& p, MList& m, u64 tag) {
  int f = ::open(p.c_str(), O_RDONLY);
  CHECK(f >= 0, "cannot open %s", p.c_str());
  struct stat st;
  CHECK(!fstat(f, &st) && st.st_size >= (off_t)sizeof(FHead), "size of %s", p.c_str());
  const u8* q = (const u8*)mmap(nullptr, st.st_size, PROT_READ, MAP_PRIVATE | MAP_FILE, f, 0);
  CHECK(q != MAP_FAILED, "mmap %s", p.c_str());
  ::close(f);
  memcpy(&m.h, q, sizeof(FHead));
  CHECK(m.h.magic == 0x334c5253334d53ull && m.h.tag == tag, "bad header in %s", p.c_str());
  size_t o = sizeof(FHead);
  u64 sum = 1;
  for (int i = 0; i < NSEG; i++) {
    m.d[i] = q + o;
    o += m.h.len[i];
    CHECK(o <= (size_t)st.st_size, "short file %s", p.c_str());
    sum = hashBytes(m.d[i], m.h.len[i], sum + m.h.n[i]);
  }
  CHECK(sum == m.h.sum, "checksum of %s", p.c_str());
}
static void pushM(Th& h, const MList& m, vector<u32>& v) {
  for (int s = 0; s < NSEG; s++) {
    if (!m.h.n[s]) continue;
    v.resize(m.h.n[s]);
    decodeSeg(m.d[s], m.h.n[s], m.h.r[s], s, v.data());
    for (size_t i = 0; i < v.size();) {
      u32 P = v[i] / NIN;
      int n = 0;
      while (i < v.size() && v[i] / NIN == P) h.in[n++] = v[i++] - P * NIN;
      keysOf(h.K, P, h.in, n, h.key);
      emit(*h.st, h.key, n);
    }
  }
}
static vector<u64> tail(Ctx& X, string& deepest) {  // returns |U_L|, |U_(L+1)|, ..., 0
  Space& S = X.S;
  vector<u64> out;
  u64 u = 0;
  for (auto& f : X.fin) u += f.second[1] * S.C[f.first].orbit;
  out.push_back(u);
  vector<u64*> D, E;
  for (int t = 0; t < POOL.n; t++) D.push_back(newRow()), E.push_back(newRow());
  string pre = "u";
  int type = 3;
  for (int d = X.L; out.back(); d++) {
    double t0 = nowS();
    vector<MList> m(2520);
    POOL.each(2520, 1, [&](int, size_t k) { mapList(X.file(pre.c_str(), k), m[k], X.tag(type, k)); });
    string nx = "v" + std::to_string(d + 1);
    std::atomic<u64> tot(0), can(0);
    POOL.each(2520, 1, [&](int id, size_t k) {
      Th& h = TH[id];
      vector<u32> v;
      const Cls& C = S.C[k];
      RList O;
      u64 n0 = 0;
      for (int s = 0; s < NSEG; s++) n0 += m[k].h.n[s];
      if (n0) {
        memset(D[id], 0, ROWB);
        h.st->target(D[id], 100 + id);
        for (int s : C.st) {
          buildKer(h.K, X.M.sym[s].t, 0, 0);
          pushM(h, m[k], v);
        }
        h.st->finish();
        bool some = true;
        for (size_t q = 0; q < X.M.moves.size() && some; q++) {
          u32 z = X.M.moves[q].c[C.rep];
          int kz = S.clsOf[z];
          memset(E[id], 0, ROWB);
          h.st->target(E[id], 100 + id);
          for (int s : S.C[kz].st) {
            buildKer(h.K, composeT(composeT(S.minv[q], X.M.sym[S.symOf[z]].t), X.M.sym[s].t), 0, 0);
            pushM(h, m[kz], v);
          }
          h.st->finish();
          u64 any = 0;
          for (size_t w = 0; w < ROWW; w++) any |= D[id][w] &= E[id][w];
          some = any;
        }
        int ns = loadStab(h, S, C.st);
        vector<u8> fix(NIN);
        u64 w = 0;
        for (int s = 0; s < NSEG; s++) {
          v.clear();
          if (some)
            for (u32 P = segP(s); P < segP(s + 1); P++) {
              int n = canonFilter(h, ns, P, h.in, listBlock(D[id] + (size_t)P * WPP, h.in, 0), fix.data());
              for (int i = 0; i < n; i++) {
                v.push_back(P * NIN + h.in[i]);
                w += C.st.size() / fix[i];
              }
            }
          encodeSeg(O.s[s], v.data(), v.size(), s);
        }
        tot += w * C.orbit;
        can += O.count();
      } else
        for (int s = 0; s < NSEG; s++) encodeSeg(O.s[s], nullptr, 0, s);
      writeList(X.file(nx.c_str(), k), O, X.tag(d + 1, k));
    });
    out.push_back(tot);
    printf("U_%d: %llu states (%llu up to symmetry)  %.1f s\n", d + 1, (u64)tot, (u64)can, nowS() - t0);
    fflush(stdout);
    if (!tot) {  // the last non-empty set: print some members, spread over the classes
      u64 all = 0;
      for (auto& q : m)
        for (int s = 0; s < NSEG; s++) all += q.h.n[s];
      u64 step = std::max<u64>(1, all / 40), at = step / 2, seen = 0;
      for (int k = 0; k < 2520; k++)
        for (int s = 0; s < NSEG; s++) {
          if (at < seen + m[k].h.n[s]) {
            vector<u32> v(m[k].h.n[s]);
            decodeSeg(m[k].d[s], m[k].h.n[s], m[k].h.r[s], s, v.data());
            for (; at < seen + v.size(); at += step) {
              char b[256];
              int n = snprintf(b, sizeof b, "D %d %u", k, S.C[k].rep);
              for (int e : unrank(v[at - seen], 0)) n += snprintf(b + n, sizeof b - n, " %d", e);
              snprintf(b + n, sizeof b - n, " %d\n", d + 1);
              deepest += b;
            }
          }
          seen += m[k].h.n[s];
        }
    }
    for (int k = 0; k < 2520; k++) munmap((void*)(m[k].d[0] - sizeof(FHead)), 1);
    pre = nx;
    type = d + 1;
  }
  return out;
}

int main(int ac, char** av) {
  CHECK(ac >= 4, "usage: search <metric> <A> <L> [key=value ...]");
  setvbuf(stdout, nullptr, _IOLBF, 0);
  std::map<string, string> opt;
  for (int i = 4; i < ac; i++) {
    string s = av[i];
    size_t e = s.find('=');
    CHECK(e != string::npos, "option %s", av[i]);
    opt[s.substr(0, e)] = s.substr(e + 1);
  }
  int met = atoi(av[1]), comp = opt.count("comp") ? atoi(opt["comp"].c_str()) : 0;
  if (opt.count("cap")) MEMCAP = atof(opt["cap"].c_str());
  CHECK(MEMCAP <= 7, "the memory cap may not be above 7 GB");
  double T0 = nowS();
  startMemGuard();
  buildIndex();
  buildQuad();
  initThreads(opt.count("threads") ? atoi(opt["threads"].c_str()) : 10);
  Model M(met, comp);
  Space S(M);
  Ctx X(M, S);
  X.met = met;
  X.comp = comp;
  X.A = atoi(av[2]);
  X.L = atoi(av[3]);
  X.H = X.L - X.A;
  CHECK(X.H == 3 || X.H == 4, "L - A must be 3 or 4");
  static const char* NM[3] = {"SSTM", "OBTM", "BTM"};
  const char* data = getenv("CUBE_DATA");
  CHECK(data || opt.count("dir"), "set CUBE_DATA to a folder for the data files (see DATA.md), or use dir=FOLDER");
  X.dir = opt.count("dir") ? opt["dir"] : string(data) + "/ms3_review/" + NM[met] + (comp ? "33" : "");
  if (opt.count("reserve")) X.reserve = atof(opt["reserve"].c_str());
  if (opt.count("stop")) X.stop = atoi(opt["stop"].c_str());
  if (opt.count("elim")) X.elim = atof(opt["elim"].c_str());
  if (opt.count("fmt")) X.fmt = atoi(opt["fmt"].c_str());
  if (opt.count("batch")) X.batch = atoi(opt["batch"].c_str());
  if (opt.count("only")) {
    std::fill(X.want.begin(), X.want.end(), 0);
    for (char* p = strtok(&opt["only"][0], ","); p; p = strtok(nullptr, ",")) X.want.at(atoi(p)) = 1;
  }
  CHECK(!system(("mkdir -p '" + X.dir + "'").c_str()), "mkdir");
  printf("%s, %zu moves of cost 1, A = %d, L = %d, folder %s, free disk %.1f GB\n", NM[met], M.moves.size(), X.A, X.L, X.dir.c_str(), diskFreeGB(X.dir.c_str()));
  X.openJournal();
  int deep = opt.count("bfsx") ? atoi(opt["bfsx"].c_str()) : X.A;
  size_t wanted = std::count(X.want.begin(), X.want.end(), 1);
  bfs(X, deep);
  printf("layer %d: %llu states up to symmetry, %.2f GB in memory; S_%d: %llu, %.2f GB; footprint %.2f GB, %.0f s\n", X.A, X.SA.total(), X.SA.used / 1e9, X.A - 1, X.SB.total(), X.SB.used / 1e9, footGB(), nowS() - T0);
  X.diskCheck();
  X.cover = opt.count("mode") ? opt["mode"] == "cover" : X.H == 4;
  printf("mode %s\n", X.cover ? "cover" : "axes");
  {
    Pass P = makePass(X, 1), Q;
    if (X.cover) coverPass(X, P);
    else {
      Q = makePass(X, 2);
      for (int k = 0; k < 2520; k++) {  // lists of finished steps that an interrupted run may have left behind
        if (X.views.count(k) && X.views[k] == 2) unlink(X.file("a", k).c_str());
        if (X.fin.count(k)) unlink(X.file("s", k).c_str());
      }
    }
    runBlocks(X, P, X.cover ? nullptr : &Q);
  }
  for (int k = 0; k < 2520; k++) CHECK(!X.want[k] || X.views[k] == (X.cover ? X.need[k] : 2), "class %d: %d axis tests", k, X.views[k]);
  if (X.cover) {
    eliminate(X);
    writeProbes(X);
  }
  for (int k = 0; k < 2520; k++) CHECK(!X.want[k] || X.fin.count(k), "class %d is not finished", k);
  // checks between the passes
  size_t cmp = 0;
  for (auto& q : X.cc) {
    for (auto& v : q.second) {
      CHECK((int)v.size() == X.H - 1, "counts of class %d", q.first);
      CHECK(v == q.second[0], "two evaluations of class %d give different counts", q.first);
      cmp++;
      for (size_t j = 0; j < v.size(); j++)
        if (X.A + 1 + j < X.cnt.size()) CHECK(v[j] == X.cnt[X.A + 1 + j][q.first], "class %d: |S_%zu| differs from the breadth-first search", q.first, X.A + 1 + j);
    }
  }
  printf("counts of %zu classes agree over %zu evaluations%s\n", X.cc.size(), cmp, deep > X.A ? " and with the breadth-first search" : "");
  if (deep >= X.L) {
    for (auto& f : X.fin) CHECK(f.second[1] == NPI - X.cnt[X.L][f.first], "class %d: |U_%d| = %llu, the breadth-first search gives %llu", f.first, X.L, f.second[1], NPI - X.cnt[X.L][f.first]);
    printf("|U_%d| agrees with the breadth-first search for %zu classes\n", X.L, X.fin.size());
  }
  if (wanted < 2520) {
    printf("test run finished, %.0f s, peak memory %.2f GB\n", nowS() - T0, PEAK);
    _exit(0);
  }
  CHECK(X.fin.size() == 2520, "only %zu classes finished", X.fin.size());
  string deepest;
  vector<u64> U = tail(X, deepest);
  // the table
  vector<u64> ball;
  for (int d = 0; d <= X.A; d++) {
    u64 a = 0;
    for (int k = 0; k < 2520; k++) a += X.cnt[d][k] * S.C[k].orbit;
    ball.push_back(a);
  }
  for (int j = 0; j < X.H - 1; j++) {
    u64 a = 0;
    for (int k = 0; k < 2520; k++) a += X.cc.at(k)[0][j] * S.C[k].orbit;
    ball.push_back(a);
  }
  for (u64 u : U) ball.push_back(ALL_STATES - u);
  printf("\nRESULT %s%s\n", NM[met], comp ? " with R L', U D'" : "");
  int last = 0;
  for (size_t d = 0; d < ball.size(); d++) {
    u64 l = ball[d] - (d ? ball[d - 1] : 0);
    if (l) last = d;
    printf("LAYER %2zu %20llu\n", d, l);
  }
  CHECK(ball.back() == ALL_STATES, "the layers do not add up");
  printf("sum of the layers = %llu = all states\nMAXIMUM DISTANCE %d, reached by %llu states\n", ball.back(), last, ball[last] - ball[last - 1]);
  FILE* f = fopen((X.dir + "/deepest.txt").c_str(), "w");
  CHECK(f, "deepest.txt");
  fputs(deepest.c_str(), f);
  fclose(f);
  printf("time of this run %.0f s, peak memory %.2f GB\n", nowS() - T0, PEAK);
  fflush(stdout);
  _exit(0);
}
