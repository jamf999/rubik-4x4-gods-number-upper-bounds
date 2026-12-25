// merged_stage3_btmc.cpp -- merged stage 3 in BTM with four more moves of cost 1: the compounds R L', R' L, U D' and U' D.
//
//   ./merged_stage3_btmc         full search: prints every layer size and the maximum depth D
//   ./merged_stage3_btmc check   builds the ball S_A, runs the self checks, forecasts time and disk space, then stops
//   ./merged_stage3_btmc tail    only steps C and D, from the shard files of a finished step B
// Temporary files go to $MS3_DIR, default $TMPDIR/merged_stage3_btmc.  MS3_KEEP=1 keeps the final shards (all states farther than LAST moves).
// MS3_SAVE=m saves the state of step B every m minutes; if the search is interrupted, the same command continues from there.
// MS3_PLAIN=1 leaves the compounds out; the program then repeats the search of merged_stage3.cpp in BTM.
//
// RESULT (computed 2026-12-24; 29 minutes on an M4 next to other jobs, 5.8 GB of memory, 4.4 GB of disk): D = 14, all states reached.
//   depths 0-8:  4, 12, 228, 2992, 41320, 582836, 8123724, 114252464, 1582278324
//   depth  9:     20,834,004,380     depth 11:  2,549,899,099,380     depth 13: 11,417,898,740,608
//   depth 10:    255,129,104,960     depth 12: 13,887,737,605,312     depth 14:     32,090,243,456  (502,361,188 slots in 9,599,318 rows)
//   Without the compounds D = 15 (merged_stage3.cpp).  Log: btm_compound/logs/full_run_btmc_D14.log.  Checks: btm_compound/README.md.
//
// WHY THE COMPOUNDS COST 1.  Turn the two inner layers like L (the slice move M) and then the whole cube like R: that is R L'.  In BTM it is one
//   block turn, and turning the cube in the hands is free.  btm_compound/compounds.py tries all 63 block turns with all 24 regrips on 96 stickers:
//   these four are the only ones besides the 29 moves of H2 that keep the space of merged stage 3 (R2 L2 and the like already cost 1).
//
// A copy of merged_stage3.cpp, which see for the other metrics.  Differences: the compounds in setupGeometry(), the known layer sizes, larger tables
// for the larger ball, no other metrics.
//
// Geometry, symmetry and hash search are ported from an earlier program for the first layers.
//
// STATE.  (pi, column).  pi = matching of 12 low wing slots to 12 high wing slots, always even (12!/2 of them).
//   column = (UD, RL, FB centre patterns, last parity), 70*70*12*2 = 117,600.  28,165,294,080,000 states in all.
// SYMMETRY.  64 = 16 geometric x 4 recolourings.  The recolourings act freely on columns only, leaving 29,400
//   "reduced" columns; the geometric ones pick a canonical pi, leaving 14,999,140 rows.  S_d(row) = set of reduced
//   columns within distance d.  A slot of a row with stabilizer order s stands for 64/s states.
//
// STEP A.  Hash-table search to depth 8 (checked against the known layer sizes), then row-wise pulls
//       S_{d+1}(p) = S_d(p)  u  U_m m^-1 S_d(m p)                                                        (*)
//   up to the ball S_A, which stays in RAM, coded: A = 10 in BTM (2.45e9 classes) and in SSTM (0.66e9), A = 11 in OBTM (1.98e9).
//
// STEP B.  k more layers at once: k = 3 in BTM, up to L = A+k = 13; k = 4 in OBTM and SSTM, where layers grow more slowly, up to
//   L = 15 and L = 14.
//   S_L is needed for every row but only its complement is stored.  Applying (*) k times to every row separately evaluates
//   S_{L-1} for each row again from every neighbour.  Instead the last pull is split by the axis of its move:
//       S_L(p) = C_UD(p) u C_RL(p) u C_FB(p),   C_X(p) = S_{L-1}(p) u U_{m on axis X} m^-1 S_{L-1}(m p).
//   The moves on one axis form a group, so C_X on a whole coset ("block") of 32 (UD, RL) or 8 (FB) rows needs S_{L-1} on
//   that block only.  There it is the union of w^-1 S_A(w p) over all words w of at most k-1 moves, and the rows of a block
//   share the words that start on its axis (blockTop).
//   A row is unresolved iff it is missed by all three, so the program intersects complements:
//     pass 1  all UD/RL blocks (one kind: a symmetry swaps the two axes).  Each row lies in one UD and one RL block.
//             The first block to reach a row writes its uncovered columns to a bucket file, the second intersects.
//     pass 2  all FB blocks.  Output: the exact complement of S_L, in shard files.
//   Every layer is computed from the finished previous one; nothing is ever updated in place.
//
// STEP C.  Res_{d+1} = { s in Res_d : m s in Res_d for every move m } until empty.      STEP D.  Coverage check.
//
// SELF CHECKS (any failure aborts): table identities are verified exhaustively, and so is that the words used for each row of a
//   block are exactly all words of at most k-1 moves; the row-wise pull reproduces the hash search exactly; |S_{L-1}(row)| is
//   computed three times from different blocks and must agree; a literal, slow implementation of the k-fold pull
//   (*) is compared with the result on random and on symmetric rows; every row must be finished exactly once by
//   each pass; the unresolved set of a row must be closed under its stabilizer.
#include "up4.h"
#include <arm_neon.h>
#include <fcntl.h>
#include <mach/mach.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <unistd.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdarg>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <memory>
#include <mutex>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

static const int T = 10;                        // threads
static const u64 MEM_CAP = 6800000000ull;       // the watchdog aborts above this footprint (hard limit: 7 GB)
static const u64 DISK_RESERVE = 8000000000ull;  // never leave less free disk space than this
static const u64 ALL_STATES = 28165294080000ull, ALL_CLASSES = 440113212144ull;
static const u32 NROWS = 14999140;
// A, k and L of step B.  These are the values for BTM; main() changes them for the other metrics.
static int BALL = 10, HOPS = 3, LAST = 13;
// Storage of the rows of a ball, see encodeRow().  These values give the smallest size; more bitmaps and plain lists are faster to load.
static u32 HEAVY = 3675;  // rows with more elements than this are bitmaps, of 3,675 bytes
static double SKIPS = 1;  // the others are gap coded if that takes at most this many skip bytes per element, and plain lists if not
static int SAVE = 0;      // seconds between two checkpoints of step B, 0 = none
static const u64 SAVE_BYTES = 2000000000ull;  // also save when files of this size wait for the next checkpoint to be deleted
static double before = 0;                     // seconds used by the interrupted runs that this one continues

//====================================================================================================== utilities
static const chrono::steady_clock::time_point T0 = chrono::steady_clock::now();
static double el() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); }
[[noreturn]] static void die(const char* f, ...) {
  va_list a;
  va_start(a, f);
  fflush(stdout);
  printf("FATAL: ");
  vprintf(f, a);
  printf("\n");
  fflush(stdout);
  va_end(a);
  _exit(1);
}
#define CHECK(x, ...)                                                                                                                                \
  do {                                                                                                                                               \
    if (!(x)) die(__VA_ARGS__);                                                                                                                      \
  } while (0)
static u64 footprint() {
  task_vm_info_data_t v;
  mach_msg_type_number_t n = TASK_VM_INFO_COUNT;
  return task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&v, &n) == KERN_SUCCESS ? v.phys_footprint : 0;
}
static atomic<u64> peakMem(0);
static void startWatchdog() {
  thread([] {
    for (;;) {
      u64 f = footprint();
      if (f > peakMem) peakMem = f;
      if (f > MEM_CAP) die("memory footprint %.2f GB exceeds the cap", f / 1e9);
      this_thread::sleep_for(chrono::milliseconds(100));
    }
  }).detach();
}
static u8* bigAlloc(size_t n) {  // page-granular, zeroed, refuses to pass the memory cap
  CHECK(footprint() + n < MEM_CAP, "refusing to allocate %.2f GB on top of %.2f GB", n / 1e9, footprint() / 1e9);
  void* p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
  CHECK(p != MAP_FAILED, "mmap failed");
  return (u8*)p;
}
template<class F> static void par(size_t N, size_t ch, F f) {  // f(begin, end, thread)
  atomic<size_t> nx(0);
  vector<thread> th;
  ch = max<size_t>(1, ch);
  for (int t = 0; t < T; t++)
    th.emplace_back([&, t] {
      for (;;) {
        size_t a = nx.fetch_add(ch);
        if (a >= N) return;
        f(a, min(N, a + ch), t);
      }
    });
  for (auto& t : th) t.join();
}

//====================================================================================================== geometry
static int met = 2;         // BTM
static bool PLAIN = false;  // leave the compounds out
static int cost(const BM& m) {
  bool o = m.i == 0 || m.j == 3;
  int w = m.j - m.i + 1;
  return met == 2 ? 1 : met == 1 ? (o ? 1 : 2) : w;
}
static bool so(const BM& m) { return m.i == m.j && (m.i == 0 || m.i == 3); }
static bool H2(const BM& m) { return m.t == 2 || (so(m) && m.ax != 2); }  // U D L R free, everything else half turns
static u32 mp(const u8* d, u32 s) {
  u32 o = 0;
  for (int i = 0; i < 24; i++)
    if (s >> i & 1) o |= 1u << d[i];
  return o;
}
static int sgnv(const vector<int>& p) {
  int s = 0;
  for (size_t i = 0; i < p.size(); i++)
    for (size_t j = 0; j < i; j++) s ^= p[j] > p[i];
  return s;
}
static u32 fm(int f) {
  u32 r = 0;
  for (int i = 0; i < 24; i++)
    if (FACE[i] == f) r |= 1u << i;
  return r;
}
static int lo[12], hi[12], inL[24], inH[24];
static u32 UDs, RLs, FBs;
static vector<u32> pU, pR, pF;
static map<u32, int> iU, iR, iF;
static const int FC = 117600;  // full columns c = ((ud*70+rl)*12+fb)*2+b
struct St {
  u8 p[12];
  int c;
};
struct Mv {
  int L[12], H[12], ax;
  vector<int> c;
  int i, j, t;  // the block that is turned; i = 1, j = 2 and an odd t mean a compound: these two layers turn, then the whole cube by 4-t
};
static vector<Mv> mvs;  // pi'(L i) = H(pi i)
struct Sy {
  bool sw, ax;
  int A[12], B[12], inv[12];
  vector<int> c[4];
};  // sw=0: pi'(A i)=B(pi i); sw=1: pi'(B(pi i))=A i
static vector<Sy> sy;
static set<int> goals;
static int idSym = -1, swSym = -1;
static St app(const Mv& m, const St& s) {
  St o;
  for (int i = 0; i < 12; i++) o.p[m.L[i]] = m.H[s.p[i]];
  o.c = m.c[s.c];
  return o;
}
static void symp(const Sy& g, const u8* p, u8* o) {
  if (!g.sw)
    for (int i = 0; i < 12; i++) o[g.A[i]] = g.B[p[i]];
  else
    for (int i = 0; i < 12; i++) o[g.B[p[i]]] = g.A[i];
}
static u64 rowkey(const u8* p) {
  u64 k = 0;
  for (int i = 0; i < 10; i++) k = k << 4 | p[i];
  return k;
}  // the last two entries follow from parity
static u64 key(const u8* p, int c) { return rowkey(p) * FC + c; }
static void unrow(u64 k, u8* p) {
  int us = 0;
  for (int i = 9; i >= 0; i--) {
    p[i] = k & 15;
    us |= 1 << p[i];
    k >>= 4;
  }
  int a = -1, b = -1;
  for (int i = 0; i < 12; i++)
    if (!(us >> i & 1)) {
      if (a < 0) a = i;
      else b = i;
    }
  p[10] = a;
  p[11] = b;
  int s = 0;
  for (int i = 0; i < 12; i++)
    for (int j = 0; j < i; j++) s ^= p[j] > p[i];
  if (s) swap(p[10], p[11]);
}
static St unkey(u64 k) {
  St s;
  s.c = k % FC;
  unrow(k / FC, s.p);
  return s;
}
// canonical representative of a state under all 64 symmetries: smallest row first, then smallest column
static u64 canon(const St& s, int* stab = 0) {
  u8 q[12];
  for (int i = 0; i < 12; i++) q[s.p[i]] = i;
  int n = 0;
  u64 bp = ~0ull;
  int bc = 1 << 30;
  for (auto& g : sy) {
    u64 k = 0;
    bool bad = false;
    int bt = 0;
    for (int i = 0; i < 10; i++) {
      int v = !g.sw ? g.B[s.p[g.inv[i]]] : g.A[q[g.inv[i]]];
      k = k << 4 | v;
      if (!bt) {
        int w = (bp >> (4 * (9 - i))) & 15;
        if (bp == ~0ull || v < w) bt = 1;
        else if (v > w) {
          bad = true;
          break;
        }
      }
    }
    if (bad) continue;
    if (k < bp) {
      bp = k;
      bc = 1 << 30;
      n = 0;
    }
    for (int r = 0; r < 4; r++) {
      int c = g.c[r][s.c];
      if (c < bc) {
        bc = c;
        n = 1;
      } else if (c == bc) n++;
    }
  }
  if (stab) *stab = n;
  return bp * FC + bc;
}
static u64 rowcanonSlow(const u8* p, int& g, vector<int>* st = 0) {  // scalar reference version
  u64 b = ~0ull;
  for (int i = 0; i < 16; i++) {
    u8 o[12];
    symp(sy[i], p, o);
    u64 k = rowkey(o);
    if (k < b) {
      b = k;
      g = i;
      if (st) st->clear();
    }
    if (k == b && st) st->push_back(i);
  }
  return b;
}
static St randomState(mt19937_64& rng) {
  St s;
  vector<int> v(12);
  for (int i = 0; i < 12; i++) v[i] = i;
  for (int i = 11; i > 0; i--) swap(v[i], v[rng() % (i + 1)]);
  if (sgnv(v)) swap(v[0], v[1]);
  for (int i = 0; i < 12; i++) s.p[i] = v[i];
  s.c = rng() % FC;
  return s;
}
static void setupGeometry() {
  memset(inL, -1, sizeof inL);
  memset(inH, -1, sizeof inH);
  {
    int k = 0;
    for (int e = 1; e >= 0; e--)
      for (int i = 0; i < 24; i++)
        if (WCLASS[i] == 0 && WE[i] == e) {
          lo[k] = i;
          hi[k] = PARTNER[i];
          inL[i] = k;
          inH[PARTNER[i]] = k;
          k++;
        }
  }
  RLs = fm(0) | fm(1);
  UDs = fm(2) | fm(3);
  FBs = fm(4) | fm(5);
  for (u32 m = 0; m < 1u << 24; m++)
    if (__builtin_popcount(m) == 4) {
      if (!(m & ~UDs)) {
        iU[m] = pU.size();
        pU.push_back(m);
      }
      if (!(m & ~RLs)) {
        iR[m] = pR.size();
        pR.push_back(m);
      }
    }
  {
    vector<u32> v{fm(4)};
    set<u32> D{fm(4)};
    for (size_t k = 0; k < v.size(); k++)
      for (auto& m : BMV)
        if (H2(m)) {
          u32 t = mp(m.x, v[k]);
          if (D.insert(t).second) v.push_back(t);
        }
    for (u32 x : D) {
      iF[x] = pF.size();
      pF.push_back(x);
    }
  }
  CHECK(pU.size() == 70 && pR.size() == 70 && pF.size() == 12, "centre pattern counts");
  auto cubie = [&](const u8* c) {
    vector<int> q(8);
    for (int i = 0; i < 24; i++) q[CCUB[i]] = CCUB[c[i]];
    return sgnv(q);
  };
  auto ci = [&](u32 d, u32 l, u32 b, int par) { return ((iU.at(d) * 70 + iR.at(l)) * 12 + iF.at(b)) * 2 + par; };
  for (auto& m : BMV)
    if (H2(m) && cost(m) == 1) {
      Mv o;
      o.ax = m.ax;
      o.i = m.i;
      o.j = m.j;
      o.t = m.t;
      for (int i = 0; i < 12; i++) {
        o.L[i] = inL[m.w[lo[i]]];
        o.H[i] = inH[m.w[hi[i]]];
        CHECK(o.L[i] >= 0 && o.H[i] >= 0, "wing classes mixed");
      }
      int s = sgnv(vector<int>(o.L, o.L + 12));
      CHECK(s == sgnv(vector<int>(o.H, o.H + 12)), "matching parity not preserved");
      int pb = s ^ cubie(m.c);
      o.c.resize(FC);
      for (int d = 0; d < 70; d++)
        for (int l = 0; l < 70; l++)
          for (int f = 0; f < 12; f++)
            for (int b = 0; b < 2; b++) o.c[((d * 70 + l) * 12 + f) * 2 + b] = ci(mp(m.x, pU[d]), mp(m.x, pR[l]), mp(m.x, pF[f]), b ^ pb);
      mvs.push_back(o);
    }
  if (!PLAIN)
    for (int ax = 0; ax < 2; ax++)
      for (int t = 1; t < 4; t += 2) {  // both outer layers of the axis turned by t
        const Mv *a = nullptr, *b = nullptr;
        for (auto& m : mvs)
          if (m.ax == ax && m.i == m.j && m.t == t) (m.i == 0 ? a : b) = &m;
        CHECK(a && b && a->i == 0 && b->i == 3, "outer turns");
        Mv o;
        o.ax = ax;
        o.i = 1;
        o.j = 2;
        o.t = 4 - t;
        for (int i = 0; i < 12; i++) {
          o.L[i] = b->L[a->L[i]];
          o.H[i] = b->H[a->H[i]];
        }
        o.c.resize(FC);
        for (int c = 0; c < FC; c++) o.c[c] = b->c[a->c[c]];
        mvs.push_back(o);
      }
  CHECK(mvs.size() == (PLAIN ? 29 : 33), "%zu moves", mvs.size());
  for (auto& s : SYM)
    if (s.det == 1) {
      u32 f[6];
      for (int k = 0; k < 6; k++) f[k] = mp(s.x, fm(k));
      if ((f[2] | f[3]) != UDs || (f[0] | f[1]) != RLs) continue;
      CHECK(iF.count(f[4]), "goal pattern");
      vector<int> sl(12);
      for (int j = 0; j < 12; j++) {
        int w = s.w[lo[j]];
        sl[j] = inL[w] >= 0 ? inL[w] : inH[w];
      }
      goals.insert(ci(f[2], f[0], f[4], sgnv(sl) ^ cubie(s.c)));
    }
  // symmetries: geometric elements keeping the F/B axis, each with the colour swaps that keep the goal set
  for (auto& s : SYM) {
    if (mp(s.x, FBs) != FBs) continue;
    Sy g;
    g.sw = inL[s.w[lo[0]]] < 0;
    for (int i = 0; i < 12; i++) {
      g.A[i] = g.sw ? inH[s.w[lo[i]]] : inL[s.w[lo[i]]];
      g.B[i] = g.sw ? inL[s.w[hi[i]]] : inH[s.w[hi[i]]];
      CHECK(g.A[i] >= 0 && g.B[i] >= 0, "symmetry mixes wing classes");
    }
    for (int i = 0; i < 12; i++)
      if (!g.sw) g.inv[g.A[i]] = i;
      else g.inv[g.B[i]] = i;
    g.ax = mp(s.x, UDs) != UDs;
    int n = 0;
    for (int fl = 0; fl < 8; fl++)
      for (int ps = 0; ps < 2; ps++) {
        vector<int> c(FC);
        bool ok = true;
        for (int d = 0; d < 70 && ok; d++)
          for (int l = 0; l < 70 && ok; l++)
            for (int f = 0; f < 12; f++) {
              u32 a = mp(s.x, pU[d]), b = mp(s.x, pR[l]), e = mp(s.x, pF[f]);
              if (g.ax) swap(a, b);
              if (fl & 1) a ^= UDs;
              if (fl & 2) b ^= RLs;
              if (fl & 4) e ^= FBs;
              if (!iF.count(e)) {
                ok = false;
                break;
              }
              for (int z = 0; z < 2; z++) c[((d * 70 + l) * 12 + f) * 2 + z] = ci(a, b, e, z ^ ps);
            }
        if (!ok) continue;
        for (int x : goals) ok &= goals.count(c[x]) > 0;
        if (ok) {
          if (n < 4) g.c[n] = c;
          n++;
        }
      }
    CHECK(n == 4, "symmetry with %d recolourings", n);
    sy.push_back(g);
  }
  CHECK(sy.size() == 16 && goals.size() == 4, "symmetry group size");
  for (int k = 0; k < 16; k++) {
    bool id = !sy[k].sw;
    for (int i = 0; i < 12; i++) id &= sy[k].A[i] == i && sy[k].B[i] == i;
    if (id) idSym = k;
    if (swSym < 0 && sy[k].ax) swSym = k;
  }
  CHECK(idSym >= 0 && swSym >= 0, "identity / axis swap not found");
  // every symmetry maps every move to exactly one move (tested on random states)
  mt19937_64 rng(12345);
  size_t bad = 0;
  vector<St> R;
  for (int i = 0; i < 40; i++) R.push_back(randomState(rng));
  set<vector<u64>> acts;
  for (auto& g : sy)
    for (int r = 0; r < 4; r++) {
      vector<u64> im;
      for (auto& s : R) {
        St o;
        symp(g, s.p, o.p);
        o.c = g.c[r][s.c];
        im.push_back(key(o.p, o.c));
      }
      acts.insert(im);
      for (auto& m : mvs) {
        int hit = 0;
        for (auto& m2 : mvs) {
          bool ok = true;
          for (auto& s : R) {
            St a = app(m, s), x, b;
            symp(g, a.p, x.p);
            x.c = g.c[r][a.c];
            symp(g, s.p, b.p);
            b.c = g.c[r][s.c];
            St y = app(m2, b);
            if (key(x.p, x.c) != key(y.p, y.c)) {
              ok = false;
              break;
            }
          }
          hit += ok;
        }
        bad += hit != 1;
      }
    }
  CHECK(acts.size() == 64 && bad == 0, "equivariance: %zu distinct actions, %zu failures", acts.size(), bad);
  // Burnside count of rows and classes
  u64 rows = 0, tot = 0;
  for (auto& g : sy) {
    u64 cnt = 0;
    int p[12], q[12];
    fill(p, p + 12, -1);
    fill(q, q + 12, -1);
    auto rec = [&](auto&& self) -> void {
      int i = 0;
      while (i < 12 && p[i] >= 0) i++;
      if (i == 12) {
        if (!sgnv(vector<int>(p, p + 12))) cnt++;
        return;
      }
      for (int v = 0; v < 12; v++)
        if (q[v] < 0) {
          vector<int> tr;
          int a = i, b = v;
          bool ok = true;
          for (;;) {
            if (p[a] == b) break;
            if (p[a] >= 0 || q[b] >= 0) {
              ok = false;
              break;
            }
            p[a] = b;
            q[b] = a;
            tr.push_back(a);
            int na, nb;
            if (!g.sw) {
              na = g.A[a];
              nb = g.B[b];
            } else {
              na = g.B[b];
              nb = g.A[a];
            }
            a = na;
            b = nb;
          }
          if (ok) self(self);
          for (int z : tr) {
            q[p[z]] = -1;
            p[z] = -1;
          }
        }
    };
    if (&g == &sy[idSym]) cnt = 239500800;
    else rec(rec);
    rows += cnt;
    for (int r = 0; r < 4; r++) {
      u64 fc = 0;
      for (int c = 0; c < FC; c++) fc += g.c[r][c] == c;
      tot += cnt * fc;
    }
  }
  CHECK(rows == 16ull * NROWS && tot == 64 * ALL_CLASSES, "Burnside counts %llu %llu", rows, tot);
  printf("BTM %s compounds: %zu moves, 4 goals, 16 x 4 symmetries, equivariance ok, Burnside: %u rows, %llu classes  (%.1fs)\n",
         PLAIN ? "without" : "with", mvs.size(), NROWS, ALL_CLASSES, el());
}

//====================================================================================================== reduced columns
// Reduced column = (cell, fb), cell = d*35 + l.  d, l = UD, RL pattern up to complement; the two recolourings that
// complement (UD,FB) and (RL,FB) are used to reach the representatives.  fb = 8*plane + 4*parity + position: the 12 FB patterns
// split into three blocks of four ("planes") that every move permutes, so a set of columns is three 35 x 35 byte arrays.
static const int NC = 29400, ND = 35, NCELL = 1225, NW = 460;  // NW = 64-bit words of a linear bitmap
static vector<u16> red;
static vector<int> repc;
static int cls70[2][70];
static bool isRep[2][70];
static vector<vector<u16>> cm, ci_, sc, si;  // move / symmetry on reduced columns, and inverses
static int fbcode[12][2];
static vector<u16> inverse(const vector<u16>& p) {
  vector<u16> q(p.size());
  for (size_t i = 0; i < p.size(); i++) q[p[i]] = i;
  return q;
}
static void setupColumns() {
  for (int a = 0; a < 2; a++) {
    auto& P = a ? pR : pU;
    auto& I = a ? iR : iU;
    u32 all = a ? RLs : UDs;
    int k = 0;
    for (int i = 0; i < 70; i++)
      if (i < I.at(all ^ P[i])) {
        cls70[a][i] = cls70[a][I.at(all ^ P[i])] = k++;
        isRep[a][i] = true;
        isRep[a][I.at(all ^ P[i])] = false;
      }
    CHECK(k == ND, "pattern classes");
  }
  // planes: a partition of the 6 complementary pairs of FB patterns into 3 blocks of 2 that all moves preserve
  vector<array<int, 2>> pr;
  for (int f = 0; f < 12; f++) {
    int g = iF.at(FBs ^ pF[f]);
    if (f < g) pr.push_back({f, g});
  }
  CHECK(pr.size() == 6, "FB pairs");
  int found = 0;
  for (int a = 1; a < 6; a++) {
    vector<int> rest;
    for (int i = 1; i < 6; i++)
      if (i != a) rest.push_back(i);
    for (int b = 1; b < 4; b++) {
      vector<int> o{0, a, rest[0], rest[b]};
      for (int i = 1; i < 4; i++)
        if (i != b) o.push_back(rest[i]);
      int blk[12];
      for (int i = 0; i < 6; i++) blk[pr[o[i]][0]] = blk[pr[o[i]][1]] = i / 2;
      bool ok = true;
      for (auto& m : mvs) {
        int im[3] = {-1, -1, -1};
        for (int f = 0; f < 12; f++) {
          int g = m.c[f * 2] / 2 % 12;
          if (im[blk[f]] < 0) im[blk[f]] = blk[g];
          ok &= im[blk[f]] == blk[g];
        }
      }
      if (ok && !found++)
        for (int i = 0; i < 6; i++)
          for (int j = 0; j < 2; j++)
            for (int z = 0; z < 2; z++) fbcode[pr[o[i]][j]][z] = (i / 2) * 8 + z * 4 + (i % 2) * 2 + j;
    }
  }
  CHECK(found >= 1, "no invariant blocks of FB patterns");
  const Sy& e = sy[idSym];
  int rU = -1, rR = -1;  // recolourings flipping (UD,FB) and (RL,FB)
  for (int r = 0; r < 4; r++) {
    int c = e.c[r][0];
    bool u = c / 1680 != 0, l = c / 24 % 70 != 0;
    if (u && !l) rU = r;
    if (l && !u) rR = r;
  }
  CHECK(rU >= 0 && rR >= 0, "recolourings");
  red.resize(FC);
  repc.assign(NC, -1);
  vector<int> cnt(NC, 0);
  for (int c0 = 0; c0 < FC; c0++) {
    int c = c0;
    if (!isRep[0][c / 1680]) c = e.c[rU][c];
    if (!isRep[1][c / 24 % 70]) c = e.c[rR][c];
    int d = c / 1680, l = c / 24 % 70;
    CHECK(isRep[0][d] && isRep[1][l], "normal form");
    int x = (cls70[0][d] * ND + cls70[1][l]) * 24 + fbcode[c / 2 % 12][c & 1];
    red[c0] = x;
    cnt[x]++;
    if (c == c0) repc[x] = c;
  }
  for (int x = 0; x < NC; x++) CHECK(cnt[x] == 4 && repc[x] >= 0, "reduced column %d has %d members", x, cnt[x]);
  for (int c = 0; c < FC; c++)
    for (int r = 0; r < 4; r++) CHECK(red[e.c[r][c]] == red[c], "recolouring changes the reduced column");
  for (auto& m : mvs) {
    vector<u16> p(NC);
    for (int x = 0; x < NC; x++) p[x] = red[m.c[repc[x]]];
    for (int c = 0; c < FC; c++) CHECK(p[red[c]] == red[m.c[c]], "move not well defined on reduced columns");
    cm.push_back(p);
    ci_.push_back(inverse(p));
  }
  for (auto& g : sy) {
    vector<u16> p(NC);
    for (int x = 0; x < NC; x++) p[x] = red[g.c[0][repc[x]]];
    for (int c = 0; c < FC; c++)
      for (int r = 0; r < 4; r++) CHECK(p[red[c]] == red[g.c[r][c]], "symmetry not well defined on reduced columns");
    sc.push_back(p);
    si.push_back(inverse(p));
  }
  for (u32 x = 0; x < (u32)NC; x++) CHECK(x * 43691u >> 20 == x / 24, "division by multiplication");
}
// Column permutations factor as d->d', l->l' (or swapped), fb -> F[flag][fb] with flag = fd[d]^fl[l].  Verified on all 29,400 columns.
struct Prod {
  bool sw;
  u8 D[ND], L[ND], fd[ND], fl[ND], F[2][24];
};
static Prod factor(const vector<u16>& P) {
  Prod r;
  auto at = [&](int d, int l, int f) { return (int)P[(d * ND + l) * 24 + f]; };
  auto dd = [](int c) { return c / 24 / ND; };
  auto ll = [](int c) { return c / 24 % ND; };
  r.sw = dd(at(0, 1, 0)) != dd(at(0, 0, 0));
  for (int f = 0; f < 24; f++) r.F[0][f] = r.F[1][f] = at(0, 0, f) % 24;
  for (int d = 0; d < ND; d++) {
    r.D[d] = r.sw ? ll(at(d, 0, 0)) : dd(at(d, 0, 0));
    r.fd[d] = at(d, 0, 0) % 24 != r.F[0][0];
    if (r.fd[d])
      for (int f = 0; f < 24; f++) r.F[1][f] = at(d, 0, f) % 24;
  }
  for (int l = 0; l < ND; l++) {
    r.L[l] = r.sw ? dd(at(0, l, 0)) : ll(at(0, l, 0));
    r.fl[l] = at(0, l, 0) % 24 != r.F[0][0];
    if (r.fl[l])
      for (int f = 0; f < 24; f++) r.F[1][f] = at(0, l, f) % 24;
  }
  for (int d = 0; d < ND; d++)
    for (int l = 0; l < ND; l++)
      for (int f = 0; f < 24; f++) {
        int x = r.sw ? r.L[l] : r.D[d], y = r.sw ? r.D[d] : r.L[l];
        CHECK(at(d, l, f) == (x * ND + y) * 24 + r.F[r.fd[d] ^ r.fl[l]][f], "column permutation does not factor");
      }
  return r;
}

//====================================================================================================== sets of columns
// Dense form: byte plane k, row d, byte l (rows padded to 48 bytes, padding always zero); bit j of the byte is fb = 8k+j.
// Linear form: bit c = 24*cell + fb of a 29,400-bit string.
static const int STR = 48, PLN = ND * STR, DSZ = 3 * PLN;
struct alignas(128) Dense {
  u8 b[5120];
};
struct Lin {
  u64 w[480];
};  // 460 used, slack for overlapping vector stores
static inline void clr(Dense& a) { memset(a.b, 0, DSZ); }
static inline void orInto(Dense& a, const Dense& b) {
  for (int i = 0; i < DSZ; i += 16) vst1q_u8(a.b + i, vorrq_u8(vld1q_u8(a.b + i), vld1q_u8(b.b + i)));
}
static inline u32 popc(const Dense& a) {
  u32 n = 0;
  for (int i = 0; i < DSZ; i += 240) {
    uint8x16_t s = vdupq_n_u8(0);
    for (int j = 0; j < 240; j += 16) s = vaddq_u8(s, vcntq_u8(vld1q_u8(a.b + i + j)));
    n += vaddlvq_u8(s);
  }
  return n;
}
static inline void toLin(const Dense& a, Lin& o) {
  u8* q = (u8*)o.w;
  for (int d = 0; d < ND; d++)
    for (int j = 0; j < 48; j += 16) {
      const u8* p = a.b + d * STR + j;
      uint8x16x3_t v = {{vld1q_u8(p), vld1q_u8(p + PLN), vld1q_u8(p + 2 * PLN)}};
      vst3q_u8(q + d * 105 + j * 3, v);
    }
}
static inline void complementLin(Lin& a) {
  for (int i = 0; i < NW; i++) a.w[i] = ~a.w[i];
  a.w[NW - 1] &= (1ull << (NC - 64 * (NW - 1))) - 1;
}
static inline u32 popc(const Lin& a) {
  u32 n = 0;
  const u8* p = (const u8*)a.w;
  for (int i = 0; i < NW * 8; i += 160) {
    uint8x16_t s = vdupq_n_u8(0);
    for (int j = 0; j < 160; j += 16) s = vaddq_u8(s, vcntq_u8(vld1q_u8(p + i + j)));
    n += vaddlvq_u8(s);
  }
  return n;
}
template<class F> static inline void forBits(const Lin& a, F f) {
  for (int w = 0; w < NW; w++)
    for (u64 z = a.w[w]; z; z &= z - 1) f((u32)(w * 64 + __builtin_ctzll(z)));
}
static inline void permLin(const Lin& a, const u16* p, Lin& o) {
  memset(o.w, 0, sizeof o.w);
  forBits(a, [&](u32 c) {
    u32 e = p[c];
    o.w[e >> 6] |= 1ull << (e & 63);
  });
}

// Dense permutation OR: out |= P(in).  Needs an unswapped factorisation whose fb part maps planes to planes.
struct DensePerm {
  u8 dm[ND], fd[ND], kk[3];
  bool hasL, hasF;
  int fl;
  uint8x16x3_t idx, msk;
  uint8x16_t lo[2][3], hi[2][3];
};
static DensePerm mkDense(const vector<u16>& P) {
  Prod r = factor(P);
  CHECK(!r.sw, "dense permutation swaps axes");
  DensePerm o;
  memcpy(o.dm, r.D, ND);
  memcpy(o.fd, r.fd, ND);
  u8 ix[48], ms[48];
  memset(ix, 255, 48);
  memset(ms, 0, 48);
  o.hasL = o.hasF = false;
  bool fd = false, fl = false;
  for (int l = 0; l < ND; l++) {
    ix[r.L[l]] = l;
    ms[r.L[l]] = r.fl[l] ? 255 : 0;
    o.hasL |= r.L[l] != l;
    fl |= r.fl[l];
  }
  for (int d = 0; d < ND; d++) fd |= r.fd[d];
  o.fl = fl ? 2 : fd ? 1 : 0;
  for (int i = 0; i < 3; i++) {
    o.idx.val[i] = vld1q_u8(ix + 16 * i);
    o.msk.val[i] = vld1q_u8(ms + 16 * i);
  }
  for (int k = 0; k < 3; k++) {
    o.kk[k] = r.F[0][8 * k] >> 3;
    for (int g = 0; g < 2; g++) {
      u8 a[16] = {0}, b[16] = {0};
      for (int j = 0; j < 8; j++) {
        int f = r.F[g][8 * k + j];
        CHECK(f >> 3 == o.kk[k], "fb permutation splits a plane");
        if (!g) o.hasF |= f != 8 * k + j;
        for (int v = 0; v < 16; v++)
          if (v >> (j & 3) & 1) (j < 4 ? a : b)[v] |= 1 << (f & 7);
      }
      o.lo[g][k] = vld1q_u8(a);
      o.hi[g][k] = vld1q_u8(b);
    }
  }
  return o;
}
template<bool LP, int FL, bool NB, int IN = STR> static void denseOrT(const DensePerm& P, const u8* __restrict in, u8* __restrict out) {
  const uint8x16_t m15 = vdupq_n_u8(15);
  for (int k = 0; k < 3; k++) {
    const uint8x16_t l0 = P.lo[0][k], h0 = P.hi[0][k], l1 = P.lo[1][k], h1 = P.hi[1][k];
    const u8* ik = in + k * ND * IN;
    u8* ok = out + P.kk[k] * PLN;
    for (int d = 0; d < ND; d++) {
      const u8* s = ik + d * IN;
      u8* t = ok + P.dm[d] * STR;
      uint8x16x3_t v = {{vld1q_u8(s), vld1q_u8(s + 16), vld1q_u8(s + 32)}};
      const uint8x16_t fd = vdupq_n_u8(P.fd[d] ? 255 : 0);
      for (int i = 0; i < 3; i++) {
        uint8x16_t x = LP ? vqtbl3q_u8(v, P.idx.val[i]) : v.val[i], r;
        if (FL == 0) r = NB ? vorrq_u8(vqtbl1q_u8(l0, vandq_u8(x, m15)), vqtbl1q_u8(h0, vshrq_n_u8(x, 4))) : x;
        else if (FL == 1 && !P.fd[d]) r = NB ? vorrq_u8(vqtbl1q_u8(l0, vandq_u8(x, m15)), vqtbl1q_u8(h0, vshrq_n_u8(x, 4))) : x;
        else {
          uint8x16_t a = vandq_u8(x, m15), b = vshrq_n_u8(x, 4), r1 = vorrq_u8(vqtbl1q_u8(l1, a), vqtbl1q_u8(h1, b));
          if (FL == 1) r = r1;
          else {
            uint8x16_t r0 = NB ? vorrq_u8(vqtbl1q_u8(l0, a), vqtbl1q_u8(h0, b)) : x;
            r = vbslq_u8(veorq_u8(P.msk.val[i], fd), r1, r0);
          }
        }
        vst1q_u8(t + 16 * i, vorrq_u8(vld1q_u8(t + 16 * i), r));
      }
    }
  }
}
static inline void denseOr(const DensePerm& P, const Dense& a, Dense& o) {
  switch ((P.hasL ? 6 : 0) + P.fl * 2 + P.hasF) {
  case 0: return denseOrT<false, 0, false>(P, a.b, o.b);
  case 1: return denseOrT<false, 0, true>(P, a.b, o.b);
  case 2: return denseOrT<false, 1, false>(P, a.b, o.b);
  case 3: return denseOrT<false, 1, true>(P, a.b, o.b);
  case 4: return denseOrT<false, 2, false>(P, a.b, o.b);
  case 5: return denseOrT<false, 2, true>(P, a.b, o.b);
  case 6: return denseOrT<true, 0, false>(P, a.b, o.b);
  case 7: return denseOrT<true, 0, true>(P, a.b, o.b);
  case 8: return denseOrT<true, 1, false>(P, a.b, o.b);
  case 9: return denseOrT<true, 1, true>(P, a.b, o.b);
  case 10: return denseOrT<true, 2, false>(P, a.b, o.b);
  default: return denseOrT<true, 2, true>(P, a.b, o.b);
  }
}
// Bitmap form of a row: the dense form without padding, 3 planes of 35 x 35 bytes.  With row distance IN = 35 the kernels above read 13 bytes too many;
// they must then use the l permutation (LP), which drops them.
static const int BMP = 3 * ND * ND;
static inline void transpose16(const u8* s, u8* t) {  // 16 x 16 bytes, both with row distance 35
  uint8x16_t a[16], b[16];
  for (int i = 0; i < 16; i++) a[i] = vld1q_u8(s + ND * i);
  for (int r = 0; r < 2; r++) {
    for (int i = 0; i < 8; i++) {
      b[2 * i] = vzip1q_u8(a[i], a[i + 8]);
      b[2 * i + 1] = vzip2q_u8(a[i], a[i + 8]);
    }
    for (int i = 0; i < 8; i++) {
      a[2 * i] = vzip1q_u8(b[i], b[i + 8]);
      a[2 * i + 1] = vzip2q_u8(b[i], b[i + 8]);
    }
  }
  for (int i = 0; i < 16; i++) vst1q_u8(t + ND * i, a[i]);
}
static void swapAxes(const u8* __restrict in, u8* __restrict out) {  // (d, l) -> (l, d) in each plane, by nine overlapping squares
  for (int k = 0; k < 3; k++)
    for (int d : {0, 16, ND - 16})
      for (int l : {0, 16, ND - 16}) transpose16(in + (k * ND + d) * ND + l, out + (k * ND + l) * ND + d);
}
static void bitmapOr(const DensePerm& P, bool sw, const u8* in, u8* out) {  // out |= P(in), after exchanging d and l if sw
  u8 t[BMP + 16];
  if (sw) {
    swapAxes(in, t);
    in = t;
  }
  switch (P.fl * 2 + P.hasF) {
  case 0: return denseOrT<true, 0, false, ND>(P, in, out);
  case 1: return denseOrT<true, 0, true, ND>(P, in, out);
  case 2: return denseOrT<true, 1, false, ND>(P, in, out);
  case 3: return denseOrT<true, 1, true, ND>(P, in, out);
  case 4: return denseOrT<true, 2, false, ND>(P, in, out);
  default: return denseOrT<true, 2, true, ND>(P, in, out);
  }
}

// Loading a stored row: decode, permute and OR into a dense set.  The storage form is chosen per row by size, and named by its first byte:
//   0  gaps between the numbers cell*32 + fb, one byte v per step: v<255 = next element is v+1 further on, v=255 = skip 255
//   1  list of u16 = cell*32 + fb
//   2  bitmap
struct alignas(64) LoadPerm {
  u16 tc[NCELL];
  u32 tf[64];  // tc = output byte offset in a plane *2 + flag; tf[flag*32 + fb] = plane offset <<8 | bit
  bool sw;
  DensePerm dp;
};  // sw and dp are the same permutation for bitmaps
static LoadPerm mkLoad(const vector<u16>& P) {
  Prod r = factor(P);
  LoadPerm o;
  memset(o.tf, 0, sizeof o.tf);
  for (int d = 0; d < ND; d++)
    for (int l = 0; l < ND; l++) {
      int x = r.sw ? r.L[l] : r.D[d], y = r.sw ? r.D[d] : r.L[l];
      o.tc[d * ND + l] = (x * STR + y) * 2 + (r.fd[d] ^ r.fl[l]);
    }
  for (int g = 0; g < 2; g++)
    for (int f = 0; f < 24; f++) o.tf[g * 32 + f] = (r.F[g][f] >> 3) * PLN << 8 | 1 << (r.F[g][f] & 7);
  o.sw = r.sw;
  vector<u16> Q(P);
  if (r.sw)
    for (int c = 0; c < NC; c++) Q[c] = P[(c / 24 % ND * ND + c / 24 / ND) * 24 + c % 24];
  o.dp = mkDense(Q);
  return o;
}
static inline void scatter(const u8* __restrict p, u32 len, const LoadPerm& P, u8* __restrict acc) {
  if (!len) return;
  const u8* e = p + len;
  const u16* tc = P.tc;
  const u32* tf = P.tf;
  auto put = [&](u32 x, u32 mask) {
    u32 t = tc[x >> 5], u = tf[(t & 1) << 5 | (x & 31)];
    acc[(t >> 1) + (u >> 8)] |= (u8)(u & mask);
  };
  const u8 form = *p++;
  if (form == 1) {
    auto element = [&](int i) {
      u16 x;
      memcpy(&x, p + 2 * i, 2);
      put(x, ~0u);
    };
    for (; e - p >= 8; p += 8) {
      element(0);
      element(1);
      element(2);
      element(3);
    }
    for (; p != e; p += 2) element(0);
  } else if (form == 0) {
    u32 x = ~0u;
    auto step = [&](int i) {
      u32 v = p[i], em = v != 255;
      x += v + em;
      put(x, 0u - em);
    };
    for (; e - p >= 4; p += 4) {
      step(0);
      step(1);
      step(2);
      step(3);
    }
    for (; p != e; p++) step(0);
  } else bitmapOr(P.dp, P.sw, p, acc);
}
static size_t encodeRow(const Lin& a, u32 n, u8* o) {  // returns the length; the empty set has length 0
  if (!n) return 0;
  u8* q = o + 1;
  if (n > HEAVY) {
    o[0] = 2;
    memset(q, 0, BMP);
    forBits(a, [&](u32 c) { q[(c % 24 / 8 * ND + c / 24 / ND) * ND + c / 24 % ND] |= 1 << (c % 8); });
    return 1 + BMP;
  }
  u32 prev = ~0u;
  o[0] = 0;
  forBits(a, [&](u32 c) {
    u32 x = c / 24 * 32 + c % 24, v = x - prev - 1;
    prev = x;
    while (v >= 255) {
      *q++ = 255;
      v -= 255;
    }
    *q++ = v;
  });
  if ((double)(q - o - 1 - n) <= SKIPS * n) return q - o;
  o[0] = 1;
  q = o + 1;
  forBits(a, [&](u32 c) {
    u32 x = c / 24 * 32 + c % 24;
    *q++ = x;
    *q++ = x >> 8;
  });
  return q - o;
}
static u32 decodeRow(const u8* p, u32 len, u16* o) {  // sorted reduced columns
  if (!len) return 0;
  const u8* e = p + len;
  u32 n = 0;
  const u8 form = *p++;
  if (form == 0) {
    u32 x = ~0u;
    for (; p != e; p++) {
      if (*p == 255) x += 255;
      else {
        x += *p + 1;
        o[n++] = (x >> 5) * 24 + (x & 31);
      }
    }
  } else if (form == 1)
    for (; p != e; p += 2) {
      u32 x = p[0] | p[1] << 8;
      o[n++] = (x >> 5) * 24 + (x & 31);
    }
  else
    for (int c = 0; c < NC; c++)
      if (p[(c % 24 / 8 * ND + c / 24 / ND) * ND + c / 24 % ND] >> (c % 8) & 1) o[n++] = c;
  return n;
}

static void checkDense(const DensePerm& D, const vector<u16>& P, mt19937_64& rng) {  // against the plain permutation, on a random set
  Dense a, o;
  clr(a);
  clr(o);
  static Lin x, y, z;
  memset(x.w, 0, sizeof x.w);
  for (int c = 0; c < NC; c++)
    if (rng() & 1) {
      x.w[c >> 6] |= 1ull << (c & 63);
      int k = c % 24 / 8;
      a.b[k * PLN + c / 24 / ND * STR + c / 24 % ND] |= 1 << (c % 8);
    }
  toLin(a, z);
  CHECK(!memcmp(x.w, z.w, 8 * NW), "dense to linear conversion");
  denseOr(D, a, o);
  toLin(o, z);
  permLin(x, P.data(), y);
  CHECK(!memcmp(y.w, z.w, 8 * NW), "dense permutation kernel");
  CHECK(popc(o) == popc(x) && popc(x) == popc(y), "popcount");
}

//====================================================================================================== rows
struct Row {
  uint8x16_t p, q;
};  // pi and its inverse, padded with the identity on 12..15
struct RowOp {
  uint8x16_t L, Li, H, Hi;
};  // pi' = H pi L^-1
static uint8x16_t vec12(const int* a) {
  u8 t[16];
  for (int i = 0; i < 16; i++) t[i] = i < 12 ? a[i] : i;
  return vld1q_u8(t);
}
static uint8x16_t vecInv(const int* a) {
  int t[12];
  for (int i = 0; i < 12; i++) t[a[i]] = i;
  return vec12(t);
}
static RowOp mkRowOp(const int* L, const int* H) { return {vec12(L), vecInv(L), vec12(H), vecInv(H)}; }
static inline Row operator*(const RowOp& o, const Row& r) { return {vqtbl1q_u8(o.H, vqtbl1q_u8(r.p, o.Li)), vqtbl1q_u8(o.L, vqtbl1q_u8(r.q, o.Hi))}; }
static struct {
  uint8x16_t in[16], out[16], tag[8];
  bool sw[16];
} SV;  // row action of the 16 symmetries: out . (p or q) . in
static void setupSymV() {
  for (int g = 0; g < 16; g++) {
    const Sy& s = sy[g];
    SV.sw[g] = s.sw;
    SV.in[g] = s.sw ? vecInv(s.B) : vecInv(s.A);
    SV.out[g] = s.sw ? vec12(s.A) : vec12(s.B);
  }
  for (int a = 0; a < 16; a += 2) SV.tag[a / 2] = vreinterpretq_u8_u64(vcombine_u64(vcreate_u64(0xCDEF ^ a), vcreate_u64(0xCDEF ^ (a + 1))));
}
// (canonical key <<16 | smallest symmetry index that reaches it).  The key packs pi(0..11) into 48 bits, pi(0) highest.
static inline u64 canonRow(const Row& r) {
  const uint8x16_t* s[2] = {&r.p, &r.q};
  uint64x2_t best = vdupq_n_u64(~0ull);
  for (int a = 0; a < 16; a += 2) {
    uint16x8_t x = vreinterpretq_u16_u8(vqtbl1q_u8(SV.out[a], vqtbl1q_u8(*s[SV.sw[a]], SV.in[a]))),
               y = vreinterpretq_u16_u8(vqtbl1q_u8(SV.out[a + 1], vqtbl1q_u8(*s[SV.sw[a + 1]], SV.in[a + 1])));
    x = vsraq_n_u16(vshlq_n_u16(x, 4), x, 8);
    y = vsraq_n_u16(vshlq_n_u16(y, 4), y, 8);
    uint64x2_t k = vreinterpretq_u64_u8(veorq_u8(vrev64q_u8(vuzp1q_u8(vreinterpretq_u8_u16(x), vreinterpretq_u8_u16(y))), SV.tag[a / 2]));
    best = vbslq_u64(vcgtq_u64(best, k), k, best);
  }
  u64 a = vgetq_lane_u64(best, 0), b = vgetq_lane_u64(best, 1);
  return a < b ? a : b;
}
static inline Row rowOfPerm(const u8* p) {
  u8 a[16], b[16];
  for (int i = 0; i < 12; i++) {
    a[i] = p[i];
    b[p[i]] = i;
  }
  for (int i = 12; i < 16; i++) a[i] = b[i] = i;
  return {vld1q_u8(a), vld1q_u8(b)};
}
static inline void unpack48(u64 k, u8* p) {
  for (int i = 11; i >= 0; i--) {
    p[i] = k & 15;
    k >>= 4;
  }
}
static inline Row rowOfKey(u64 k48) {
  u8 p[12];
  unpack48(k48, p);
  return rowOfPerm(p);
}
static inline Row symRow(int g, const Row& r) {
  const Sy& s = sy[g];
  u8 p[16], o[12];
  vst1q_u8(p, r.p);
  symp(s, p, o);
  return rowOfPerm(o);
}

static vector<u64> rkey;
static vector<u8> stabN;  // canonical rows in increasing key order; stabilizer orders
static u64* ht;
static const u64 NSLOT = 22000003;  // open addressing, (40-bit key <<24 | id); 40 bits = pi(0..9)
static inline u64 slotOf(u64 k40) { return (u64)(((unsigned __int128)(k40 * 0x9E3779B97F4A7C15ull) * NSLOT) >> 64); }
static inline u32 probe(u64 k40, u64 s) {
  for (;;) {
    u64 v = ht[s];
    if (v >> 24 == k40) return v & 0xFFFFFF;
    CHECK(v != ~0ull, "row %010llx is not in the table", k40);
    if (++s == NSLOT) s = 0;
  }
}
static inline u32 rowId(u64 k48) { return probe(k48 >> 8, slotOf(k48 >> 8)); }
static void allSyms(const Row& r, u64 k48, vector<int>& gs) {
  gs.clear();
  u8 p[16], o[12], want[12];
  vst1q_u8(p, r.p);
  unpack48(k48, want);
  for (int g = 0; g < 16; g++) {
    symp(sy[g], p, o);
    if (!memcmp(o, want, 12)) gs.push_back(g);
  }
}
static void enumerateRows() {  // every even permutation is tested, so no row can be missed
  vector<vector<u64>> K(132);
  vector<vector<u8>> S(132);
  par(132, 1, [&](size_t a, size_t b, int) {
    for (size_t t = a; t < b; t++) {
      u8 p[16], q[16];
      for (int i = 0; i < 16; i++) p[i] = q[i] = i;
      int x = t / 11, y = t % 11;
      if (y >= x) y++;
      vector<int> gs;
      auto rec = [&](auto&& self, int i, int used, int par) -> void {
        if (i == 10) {
          int f = ~used & 0xFFF, u = __builtin_ctz(f), v = 31 - __builtin_clz(f);
          if ((par + __builtin_popcount(used >> u) + __builtin_popcount(used >> v)) & 1) swap(u, v);
          p[10] = u;
          p[11] = v;
          q[u] = 10;
          q[v] = 11;
          Row r{vld1q_u8(p), vld1q_u8(q)};
          u64 k = 0;
          for (int j = 0; j < 12; j++) k = k << 4 | p[j];
          if (canonRow(r) >> 16 == k) {
            allSyms(r, k, gs);
            K[t].push_back(k);
            S[t].push_back(gs.size());
          }
          return;
        }
        for (int v = 0; v < 12; v++)
          if (!(used >> v & 1)) {
            p[i] = v;
            q[v] = i;
            self(self, i + 1, used | 1 << v, par ^ (__builtin_popcount(used >> v) & 1));
          }
      };
      p[0] = x;
      q[x] = 0;
      p[1] = y;
      q[y] = 1;
      rec(rec, 2, 1 << x | 1 << y, x > y);
    }
  });
  for (auto& v : K) rkey.insert(rkey.end(), v.begin(), v.end());
  for (auto& v : S) stabN.insert(stabN.end(), v.begin(), v.end());
  CHECK(rkey.size() == NROWS && is_sorted(rkey.begin(), rkey.end()), "found %zu rows, expected %u", rkey.size(), NROWS);
  u64 orb = 0, sym = 0;
  for (u8 s : stabN) {
    CHECK(s && 16 % s == 0, "stabilizer order");
    orb += 16 / s;
    sym += s > 1;
  }
  CHECK(orb == 239500800, "row orbits cover %llu matchings", orb);
  ht = (u64*)bigAlloc(NSLOT * 8);
  memset(ht, 255, NSLOT * 8);
  for (u32 i = 0; i < NROWS; i++) {
    u64 k = rkey[i] >> 8, s = slotOf(k);
    while (ht[s] != ~0ull)
      if (++s == NSLOT) s = 0;
    ht[s] = k << 24 | i;
  }
  printf("rows: %u canonical matchings (matches Burnside), %llu with a symmetry of their own, covering all 239500800  (%.1fs)\n", NROWS, sym, el());
}

//====================================================================================================== storage of one layer
struct RowStore {
  static const u32 LG = 12, CH = 1 << LG, SLACK = 16;  // SLACK: loading a bitmap reads up to 13 bytes past its end
  vector<u8*> chunk;
  vector<size_t> size;
  u32* off = 0;
  atomic<u64> bytes{0};
  static u32 chunks() { return (NROWS + CH - 1) >> LG; }
  void init() {
    chunk.assign(chunks(), nullptr);
    size.assign(chunks(), 0);
    off = (u32*)bigAlloc((size_t)chunks() * (CH + 1) * 4);
  }
  static size_t ix(u32 id) { return (size_t)(id >> LG) * (CH + 1) + (id & (CH - 1)); }
  void set(u32 c, const vector<u8>& b, size_t n) {
    CHECK(n < 1ull << 32, "chunk too large");
    size[c] = n;
    if (n) {
      chunk[c] = bigAlloc(n + SLACK);
      memcpy(chunk[c], b.data(), n);
    }
    bytes += n;
  }
  const u8* row(u32 id, u32& len) const {
    const u32* o = off + ix(id);
    len = o[1] - o[0];
    return chunk[id >> LG] + o[0];
  }
  void freeAll() {
    for (size_t c = 0; c < chunk.size(); c++)
      if (size[c]) munmap(chunk[c], size[c] + SLACK);
    if (off) munmap(off, (size_t)chunks() * (CH + 1) * 4);
    chunk.clear();
    size.clear();
    off = 0;
    bytes = 0;
  }
  void take(RowStore& o) {
    freeAll();
    chunk.swap(o.chunk);
    size.swap(o.size);
    swap(off, o.off);
    bytes = o.bytes.load();
    o.bytes = 0;
  }
};
struct RowWriter {
  vector<u8> buf;
  size_t n = 0;
  void begin() { n = 0; }
  void put(const Lin& l, u32 cnt) {
    if (buf.size() < n + 2 * NC + 64) buf.resize(max(buf.size() * 2, n + 2 * NC + 64));  // enough for any form
    n += encodeRow(l, cnt, buf.data() + n);
  }
};

//====================================================================================================== distinct moves and load tables
// Moves that differ by a whole-cube rotation act identically on symmetry classes, so 30 of the 33 suffice.
struct Elem {
  int L[12], H[12];
  vector<u16> col;
  int cost;
};  // an element of the move group: rows and reduced columns
static Elem after(const Elem& b, const Elem& a) {
  Elem o;
  for (int i = 0; i < 12; i++) {
    o.L[i] = b.L[a.L[i]];
    o.H[i] = b.H[a.H[i]];
  }
  o.col.resize(NC);
  for (int c = 0; c < NC; c++) o.col[c] = b.col[a.col[c]];
  o.cost = 0;
  return o;
}  // b after a
static Elem idElem;
static u64 signature(const Elem& b, const Elem& a = idElem) {  // of "b after a"; equal iff the elements agree up to a symmetry applied afterwards
  u64 best = ~0ull;
  for (int g = 0; g < 16; g++) {
    const Sy& s = sy[g];
    u64 h = s.sw ? 77 : 33;
    auto add = [&](u64 v) {
      h = (h ^ v) * 0x9E3779B97F4A7C15ull;
      h ^= h >> 29;
    };
    for (int i = 0; i < 12; i++) {
      add(s.A[b.L[a.L[i]]]);
      add(s.B[b.H[a.H[i]]]);
    }
    for (int d = 0; d < ND; d++) add(sc[g][b.col[a.col[d * ND * 24]]]);
    for (int l = 0; l < ND; l++) add(sc[g][b.col[a.col[l * 24]]]);
    for (int f = 0; f < 24; f++) add(sc[g][b.col[a.col[f]]]);
    best = min(best, h);
  }
  return best;
}
static vector<Elem> mm;
static vector<int> mmAx;
static vector<RowOp> mrow;
static vector<DensePerm> minv;
static LoadPerm* PL;  // PL[(1+k)*16+g] = (move k)^-1 (symmetry g)^-1;  PL[g] = (symmetry g)^-1
// every storage form against the plain permutation, on random sets
static void checkForms(const LoadPerm& L, const vector<u16>& P, mt19937_64& rng) {
  static Lin x, y, z;
  static u8 buf[2 * NC + 64];
  static u16 list[NC];
  const u32 heavy = HEAVY;
  const double skips = SKIPS;
  for (int form = 0; form < 3; form++)
    for (u64 one_in : {3, 20, 400}) {
      memset(x.w, 0, sizeof x.w);
      for (int c = 0; c < NC; c++)
        if (rng() % one_in == 0 || c == NC - 1) x.w[c >> 6] |= 1ull << (c & 63);
      HEAVY = form == 2 ? 0 : NC;
      SKIPS = form == 0 ? 1e9 : -1;
      size_t n = encodeRow(x, popc(x), buf);
      memset(buf + n, 0xFF, 16);
      CHECK(buf[0] == form, "storage form %d instead of %d", buf[0], form);
      Dense o;
      clr(o);
      scatter(buf, n, L, o.b);
      toLin(o, z);
      permLin(x, P.data(), y);
      CHECK(!memcmp(y.w, z.w, 8 * NW) && popc(o) == popc(x), "loading storage form %d", form);
      memset(z.w, 0, sizeof z.w);
      for (u32 i = 0, m = decodeRow(buf, n, list); i < m; i++) z.w[list[i] >> 6] |= 1ull << (list[i] & 63);
      CHECK(!memcmp(x.w, z.w, 8 * NW), "decoding storage form %d", form);
    }
  HEAVY = heavy;
  SKIPS = skips;
}
static void setupMoves() {
  idElem.col.resize(NC);
  for (int c = 0; c < NC; c++) idElem.col[c] = c;
  for (int i = 0; i < 12; i++) idElem.L[i] = idElem.H[i] = i;
  idElem.cost = 0;
  set<u64> seen{signature(idElem)};
  for (size_t m = 0; m < mvs.size(); m++) {
    Elem e;
    memcpy(e.L, mvs[m].L, sizeof e.L);
    memcpy(e.H, mvs[m].H, sizeof e.H);
    e.col = cm[m];
    e.cost = 1;
    if (seen.insert(signature(e)).second) {
      mm.push_back(e);
      mmAx.push_back(mvs[m].ax);
    }
  }
  mt19937_64 rng(7);
  size_t n = (mm.size() + 1) * 16;
  PL = (LoadPerm*)aligned_alloc(128, n * sizeof(LoadPerm));
  vector<u8> one(3);
  for (size_t k = 0; k <= mm.size(); k++) {
    vector<u16> mi = k ? inverse(mm[k - 1].col) : idElem.col;
    if (k) {
      mrow.push_back(mkRowOp(mm[k - 1].L, mm[k - 1].H));
      minv.push_back(mkDense(mi));
      checkDense(minv.back(), mi, rng);
    }
    for (int g = 0; g < 16; g++) {
      vector<u16> P(NC);
      for (int c = 0; c < NC; c++) P[c] = mi[si[g][c]];
      PL[k * 16 + g] = mkLoad(P);
      for (int c = 0; c < NC; c++) {
        Dense a;
        if (!c) clr(a);
        int e = P[c];
        size_t at = (size_t)(e % 24 / 8) * PLN + e / 24 / ND * STR + e / 24 % ND;
        a.b[at] = 0;
        one[0] = 1;
        one[1] = c / 24 << 5 | c % 24;
        one[2] = c / 24 >> 3;
        scatter(one.data(), 3, PL[k * 16 + g], a.b);
        CHECK(a.b[at] == 1 << (e % 8), "load table");
        a.b[at] = 0;
      }
      checkForms(PL[k * 16 + g], P, rng);
    }
  }
  printf("moves distinct up to whole-cube rotation: %zu of %zu; all column tables verified  (%.1fs)\n", mm.size(), mvs.size(), el());
}

// A batch of row loads: canonicalise, then look up ids, offsets and data with prefetching between the stages.
struct Loader {
  static const int MAX = 1024;
  u64 slot[MAX], k40[MAX];
  u32 id[MAX], len[MAX];
  const u8* ptr[MAX];
  u8 g[MAX];
  int n = 0;
  int add(const Row& r) {
    CHECK(n < MAX, "too many row loads in one batch");
    u64 k = canonRow(r);
    g[n] = k & 15;
    k40[n] = k >> 24;
    slot[n] = slotOf(k40[n]);
    __builtin_prefetch(ht + slot[n]);
    return n++;
  }
  void ids(const RowStore& S) {
    for (int i = 0; i < n; i++) {
      id[i] = probe(k40[i], slot[i]);
      __builtin_prefetch(S.off + RowStore::ix(id[i]));
    }
  }
  void fetch(const RowStore& S, int i) {
    ptr[i] = S.row(id[i], len[i]);
    for (u32 x = 0; x < len[i] && x < 1024; x += 128) __builtin_prefetch(ptr[i] + x);
  }
};

//====================================================================================================== step A: the early ball
static const double KNOWN[2][9] = {{4, 12, 228, 2992, 41320, 582836, 8123724, 114252464, 1582278324},  // btm_compound/dist33.cpp
                                   {4, 12, 196, 2400, 31256, 411236, 5394424, 71473680, 937808584}};   // without compounds: full_run_D15.log
static vector<u64> within;  // within[d] = number of states at distance <= d
static void report(int d, u64 tot, const char* how) {
  while ((int)within.size() <= d) within.push_back(0);
  within[d] = tot;
  u64 lay = tot - (d ? within[d - 1] : 0);
  if (d <= 8) CHECK((double)lay == KNOWN[PLAIN][d], "layer %d has %llu states, expected %.0f", d, lay, KNOWN[PLAIN][d]);
  printf("depth %2d: %17llu states   within: %17llu (%.6f%%)   %s%s  [%.0fs, %.2f GB]\n", d, lay, tot, 100.0 * tot / ALL_STATES, how,
         d <= 8 ? ", matches the known value" : "", el(), footprint() / 1e9);
}
struct HashSet {
  atomic<u64>* t;
  u64 m;
  size_t by;
  HashSet(int b) : m((1ull << b) - 1), by(8ull << b) {
    t = (atomic<u64>*)bigAlloc(by);
    memset((void*)t, 255, by);
  }
  ~HashSet() { munmap((void*)t, by); }
  static u64 h(u64 k) {
    k ^= k >> 31;
    k *= 0x9E3779B97F4A7C15ull;
    k ^= k >> 29;
    k *= 0xD6E8FEB86659FD93ull;
    return k ^ k >> 32;
  }
  bool add(u64 k) {
    for (u64 i = h(k) & m;; i = (i + 1) & m) {
      u64 v = t[i].load(memory_order_relaxed);
      if (v == k) return false;
      if (v == ~0ull) {
        if (t[i].compare_exchange_strong(v, k)) return true;
        if (v == k) return false;
      }
    }
  }
};
static void storeFromKeys(vector<u64>& v, RowStore& S) {  // v = sorted (row id <<16 | reduced column)
  S.init();
  vector<size_t> at(RowStore::chunks() + 1);
  for (u32 c = 0; c <= RowStore::chunks(); c++) at[c] = lower_bound(v.begin(), v.end(), (u64)c << (RowStore::LG + 16)) - v.begin();
  vector<RowWriter> W(T);
  par(RowStore::chunks(), 4, [&](size_t a, size_t b, int t) {
    Lin l;
    for (size_t c = a; c < b; c++) {
      W[t].begin();
      size_t i = at[c];
      for (u32 r = 0; r < RowStore::CH; r++) {
        u64 id = (c << RowStore::LG) + r;
        S.off[RowStore::ix(id)] = W[t].n;
        memset(l.w, 0, sizeof l.w);
        u32 n = 0;
        for (; i < at[c + 1] && v[i] >> 16 == id; i++, n++) l.w[(v[i] & 0xFFFF) >> 6] |= 1ull << (v[i] & 63);
        if (n) W[t].put(l, n);
      }
      S.off[c * (RowStore::CH + 1) + RowStore::CH] = W[t].n;
      S.set(c, W[t].buf, W[t].n);
    }
  });
}
static void hashSearch(int R, RowStore& S) {  // S = everything within distance R
  HashSet B(PLAIN ? 25 : 26);
  vector<u64> fr;
  for (int c : goals) {
    St s;
    for (int i = 0; i < 12; i++) s.p[i] = i;
    s.c = c;
    u64 k = canon(s);
    if (B.add(k)) fr.push_back(k);
  }
  u64 tot = 0, cls = 0;
  for (int d = 0;; d++) {
    vector<u64> w(T, 0);
    par(fr.size(), fr.size() / 400, [&](size_t a, size_t b, int t) {
      for (size_t i = a; i < b; i++) {
        int st;
        canon(unkey(fr[i]), &st);
        w[t] += 64 / st;
      }
    });
    for (u64 x : w) tot += x;
    cls += fr.size();
    report(d, tot, "hash search");
    if (d == R) break;
    vector<vector<u64>> nx(T);
    par(fr.size(), fr.size() / 400, [&](size_t a, size_t b, int t) {
      for (size_t i = a; i < b; i++) {
        St s = unkey(fr[i]);
        for (auto& m : mvs) {
          u64 k = canon(app(m, s));
          if (B.add(k)) nx[t].push_back(k);
        }
      }
    });
    fr.clear();
    fr.shrink_to_fit();
    for (auto& v : nx) {
      fr.insert(fr.end(), v.begin(), v.end());
      vector<u64>().swap(v);
    }
  }
  vector<u64>().swap(fr);
  vector<vector<u64>> out(T);  // group by row; rows with a stabilizer are closed under it
  par(B.m + 1, 1 << 16, [&](size_t a, size_t b, int t) {
    vector<int> gs;
    for (size_t i = a; i < b; i++) {
      u64 k = B.t[i].load(memory_order_relaxed);
      if (k == ~0ull) continue;
      St s = unkey(k);
      Row r = rowOfPerm(s.p);
      u64 q = canonRow(r);
      u32 id = rowId(q >> 16);
      if (stabN[id] == 1) out[t].push_back((u64)id << 16 | sc[q & 15][red[s.c]]);
      else {
        allSyms(r, q >> 16, gs);
        for (int g : gs) out[t].push_back((u64)id << 16 | sc[g][red[s.c]]);
      }
    }
  });
  vector<u64> all;
  size_t n = 0;
  for (auto& v : out) n += v.size();
  all.reserve(n);
  for (auto& v : out) {
    all.insert(all.end(), v.begin(), v.end());
    vector<u64>().swap(v);
  }
  sort(all.begin(), all.end());
  all.erase(unique(all.begin(), all.end()), all.end());
  storeFromKeys(all, S);
  printf("hash search: %llu classes within depth %d, converted to rows  (%.0fs)\n", cls, R, el());
}
static u64 pullAll(const RowStore& A, RowStore& B) {  // B = one application of (*) to every row; returns the number of states
  B.init();
  vector<RowWriter> W(T);
  vector<u64> cnt(T, 0);
  vector<unique_ptr<Loader>> LD(T);
  for (auto& l : LD) l.reset(new Loader);
  const int M = mm.size(), BAT = 16;
  par(RowStore::chunks(), 1, [&](size_t a, size_t b, int t) {
    Loader& q = *LD[t];
    Dense acc;
    Lin l;
    for (size_t c = a; c < b; c++) {
      W[t].begin();
      u32 r0 = c << RowStore::LG, r1 = min<u32>(NROWS, r0 + RowStore::CH);
      for (u32 r = r0; r < r1; r += BAT) {
        u32 e = min(r1, r + BAT);
        q.n = 0;
        for (u32 i = r; i < e; i++) {
          Row p = rowOfKey(rkey[i]);
          for (int m = 0; m < M; m++) q.add(mrow[m] * p);
        }
        q.ids(A);
        for (int i = 0; i < q.n; i++) q.fetch(A, i);
        for (u32 i = r; i < e; i++) {
          u32 len;
          const u8* own = A.row(i, len);
          u32 any = len;
          for (int m = 0; m < M; m++) any |= q.len[(i - r) * M + m];
          B.off[RowStore::ix(i)] = W[t].n;
          if (!any) continue;
          clr(acc);
          scatter(own, len, PL[idSym], acc.b);
          for (int m = 0; m < M; m++) {
            int j = (i - r) * M + m;
            scatter(q.ptr[j], q.len[j], PL[(1 + m) * 16 + q.g[j]], acc.b);
          }
          toLin(acc, l);
          u32 n = popc(acc);
          cnt[t] += (u64)(64 / stabN[i]) * n;
          W[t].put(l, n);
        }
      }
      for (u32 r = r1; r <= r0 + RowStore::CH; r++) B.off[c * (RowStore::CH + 1) + (r - r0)] = W[t].n;
      B.set(c, W[t].buf, W[t].n);
    }
  });
  u64 s = 0;
  for (u64 x : cnt) s += x;
  return s;
}
static bool same(const RowStore& A, const RowStore& B) {
  if (memcmp(A.off, B.off, (size_t)RowStore::chunks() * (RowStore::CH + 1) * 4)) return false;
  for (u32 c = 0; c < RowStore::chunks(); c++)
    if (A.size[c] != B.size[c] || (A.size[c] && memcmp(A.chunk[c], B.chunk[c], A.size[c]))) return false;
  return true;
}

static void rowSearch(int R, RowStore& P) {  // the ball of radius R by row-wise pulls alone, starting from the goals
  u8 id[12];
  for (int i = 0; i < 12; i++) id[i] = i;
  Row r = rowOfPerm(id);
  u64 k = canonRow(r) >> 16;
  vector<int> gs;
  allSyms(r, k, gs);
  set<u64> v;
  for (int c : goals)
    for (int g : gs) v.insert((u64)rowId(k) << 16 | sc[g][red[c]]);
  vector<u64> w(v.begin(), v.end());
  storeFromKeys(w, P);
  for (int d = 1; d <= R; d++) {
    RowStore Q;
    u64 n = pullAll(P, Q);
    CHECK(n == within[d], "row-wise search has %llu states within depth %d", n, d);
    P.take(Q);
  }
}

//====================================================================================================== step B: axis blocks
struct Pull {
  u8 j;
  u8 z;
};  // row i receives dp[z] applied to the set of row j
struct Axis {
  int ax, n;
  vector<Elem> e;
  vector<int> rep;
  vector<RowOp> rop;
  vector<DensePerm> dp;
  vector<vector<Pull>> pull[4];       // pull[c][i] = the other rows of the block that are c moves on the axis away from row i, 1 <= c < HOPS
  vector<int> outer;                  // first moves b off the axis,
  vector<vector<int>> second;         // second moves m = second[b][..],
  vector<vector<vector<int>>> third;  // third moves third[b][m][..] (4 hops only)
  int loads;
};
static Axis mkAxis(int ax) {
  Axis X;
  X.ax = ax;
  X.e.push_back(idElem);
  auto same_ = [](const Elem& a, const Elem& b) { return !memcmp(a.L, b.L, sizeof a.L) && !memcmp(a.H, b.H, sizeof a.H) && a.col == b.col; };
  vector<Elem> gen;
  for (size_t m = 0; m < mvs.size(); m++)
    if (mvs[m].ax == ax) {
      Elem e;
      memcpy(e.L, mvs[m].L, sizeof e.L);
      memcpy(e.H, mvs[m].H, sizeof e.H);
      e.col = cm[m];
      gen.push_back(e);
    }
  for (size_t k = 0; k < X.e.size(); k++)
    for (auto& g : gen) {
      Elem o = after(g, X.e[k]);
      o.cost = X.e[k].cost + 1;
      bool nw = true;
      for (auto& f : X.e)
        if (same_(f, o)) {
          nw = false;
          break;
        }
      if (nw) X.e.push_back(o);
    }
  int N = X.e.size();
  auto find = [&](const Elem& o) {
    for (int i = 0; i < N; i++)
      if (same_(X.e[i], o)) return i;
    die("axis group not closed");
  };
  CHECK(N == (ax == 2 ? 16 : 64), "axis group of order %d", N);
  // the whole-cube half turn about the axis: the only non-trivial element that is itself a symmetry
  int rot = -1;
  for (int i = 1; i < N; i++)
    for (int g = 0; g < 16; g++)
      if (!sy[g].sw && !memcmp(sy[g].A, X.e[i].L, sizeof X.e[i].L) && !memcmp(sy[g].B, X.e[i].H, sizeof X.e[i].H) && sc[g] == X.e[i].col) {
        CHECK(rot < 0, "two rotations");
        rot = i;
      }
  CHECK(rot > 0, "no rotation on the axis");
  vector<int> tw(N), cst(N);
  for (int i = 0; i < N; i++) { tw[i] = find(after(X.e[rot], X.e[i])); }
  for (int i = 0; i < N; i++) {
    cst[i] = min(X.e[i].cost, X.e[tw[i]].cost);
    if (i < tw[i]) X.rep.push_back(i);
  }
  X.n = X.rep.size();
  CHECK(X.n == N / 2, "coset count");
  vector<int> inv(N);
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++)
      if (find(after(X.e[i], X.e[j])) == 0) inv[i] = j;
  mt19937_64 rng(ax + 1);
  for (int i = 0; i < N; i++) {
    X.dp.push_back(mkDense(X.e[i].col));
    checkDense(X.dp[i], X.e[i].col, rng);
  }
  for (int r : X.rep) X.rop.push_back(mkRowOp(X.e[r].L, X.e[r].H));
  // rows p_i = a_i r.  z = a_i a_j^-1 maps p_j to p_i, so z S_d(p_j) lies in S_{d+cost(z)}(p_i)
  for (int c = 1; c < HOPS; c++) X.pull[c].resize(X.n);
  for (int i = 0; i < X.n; i++)
    for (int j = 0; j < X.n; j++)
      if (i != j) {
        int z = find(after(X.e[X.rep[i]], X.e[inv[X.rep[j]]]));
        CHECK(cst[z] > 0, "two rows of a block coincide");
        if (cst[z] < HOPS) X.pull[cst[z]][i].push_back({(u8)j, (u8)z});
      }
  // Words of at most HOPS-1 moves that start off the axis, without repetitions up to symmetry: a word is left out if a shorter or earlier
  // one, or a word that starts on the axis (see blockTop), gives the same element.
  for (size_t k = 0; k < mm.size(); k++)
    if (mmAx[k] != ax) X.outer.push_back(k);
  const size_t NB = X.outer.size();
  X.second.resize(NB);
  X.third.resize(NB);
  auto covered = [&](int i, int R) {  // signatures of all words w for which blockTop, stopped at R moves, puts w^-1 S_BALL(w p_i) into row i
    set<u64> s;
    auto words = [&](int k, const Elem& x) {  // x on the axis, then T_k
      s.insert(signature(x));
      for (size_t b = 0; b < NB && k >= 1; b++) {
        Elem bx = after(mm[X.outer[b]], x);
        s.insert(signature(bx));
        for (size_t m = 0; m < X.second[b].size() && k >= 2; m++) {
          Elem mbx = after(mm[X.second[b][m]], bx);
          s.insert(signature(mbx));
          if (k >= 3)
            for (int n : X.third[b][m]) s.insert(signature(mm[n], mbx));
        }
      }
    };
    words(R, idElem);
    for (int c = 1; c <= R; c++)
      for (auto& p : X.pull[c][i]) words(R - c, X.e[inv[p.z]]);
    return s;
  };
  set<u64> all{signature(idElem)};  // every word of at most HOPS-1 moves
  for (auto& a : mm) {
    all.insert(signature(a));
    for (auto& b : mm) {
      Elem ba = after(b, a);
      all.insert(signature(ba));
      if (HOPS == 4)
        for (auto& c : mm) all.insert(signature(c, ba));
    }
  }
  set<u64> seen = covered(0, 2);
  X.loads = 1;
  for (size_t b = 0; b < NB; b++) {
    for (size_t k = 0; k < mm.size(); k++)
      if (seen.insert(signature(mm[k], mm[X.outer[b]])).second) X.second[b].push_back(k);
    X.third[b].resize(X.second[b].size());
    X.loads += 1 + X.second[b].size();
  }
  if (HOPS == 4) {
    seen = covered(0, 3);
    for (size_t b = 0; b < NB; b++)
      for (size_t m = 0; m < X.second[b].size(); m++) {
        Elem w = after(mm[X.second[b][m]], mm[X.outer[b]]);
        for (size_t k = 0; k < mm.size(); k++)
          if (seen.insert(signature(mm[k], w)).second) X.third[b][m].push_back(k);
        X.loads += X.third[b][m].size();
      }
  }
  par(X.n, 1, [&](size_t a, size_t b, int) {
    for (size_t i = a; i < b; i++) CHECK(covered(i, HOPS - 1) == all, "row %zu of the block does not cover all words of up to %d moves", i, HOPS - 1);
  });
  string in = to_string(X.pull[1][0].size());
  for (int c = 2; c < HOPS; c++) in += " + " + to_string(X.pull[c][0].size());
  printf("axis %s: blocks of %d rows, %s pulls inside, %d row loads per row; %zu %s-move elements in all\n", ax == 1 ? "UD" : "FB", X.n, in.c_str(),
         X.loads, all.size(), HOPS == 4 ? "three" : "two");
  return X;
}
// T_k(q) = u w^-1 S_BALL(w q) over the words w of at most k moves whose first move is off the axis (and the empty word).
struct Scratch {
  Dense T[4][32], cover, layer, Q, R, R2;  // T[k][i] = T_k(row i of the block);  blockTop completes T[HOPS-1] to S_{LAST-1}
  Loader q;
};
static inline void loadInto(const Loader& q, int j, int move, Dense& o) {  // o |= move^-1 S_BALL(row j of the batch); move = -1: no move
  scatter(q.ptr[j], q.len[j], PL[(1 + move) * 16 + q.g[j]], o.b);
}
static const int LA = 12;  // row data are prefetched this many loads ahead
// T_0, T_1, T_2 of one row:   T_2(p) = T_1(p) u U_b b^-1 R,   R = S_BALL(b p) u U_m m^-1 S_BALL(m b p)
static void words2(const Axis& X, const RowStore& S, const Row& row, int i, Scratch& w) {
  Loader& q = w.q;
  const int NB = X.outer.size();
  q.n = 0;
  q.add(row);
  for (int b = 0; b < NB; b++) {
    Row rb = mrow[X.outer[b]] * row;
    q.add(rb);
    for (int m : X.second[b]) q.add(mrow[m] * rb);
  }
  q.ids(S);
  int k = 0;
  for (; k < LA && k < q.n; k++) q.fetch(S, k);
  k = 0;
  auto next = [&] {
    if (k + LA < q.n) q.fetch(S, k + LA);
    return k++;
  };
  Dense &t0 = w.T[0][i], &t1 = w.T[1][i], &t2 = w.T[2][i];
  clr(t0);
  clr(t2);
  loadInto(q, next(), -1, t0);
  memcpy(t1.b, t0.b, DSZ);
  for (int b = 0; b < NB; b++) {
    clr(w.R);
    int j = next();
    loadInto(q, j, X.outer[b], t1);
    loadInto(q, j, -1, w.R);
    for (int m : X.second[b]) loadInto(q, next(), m, w.R);
    denseOr(minv[X.outer[b]], w.R, t2);
  }
  orInto(t2, t1);
}
// T_0 .. T_3 of one row:   T_3(p) = T_2(p) u U_b b^-1 U_m m^-1 Q,   Q = S_BALL(m b p) u U_n n^-1 S_BALL(n m b p)
static void words3(const Axis& X, const RowStore& S, const Row& row, int i, Scratch& w) {
  Loader& q = w.q;
  Dense &t0 = w.T[0][i], &t1 = w.T[1][i], &t2 = w.T[2][i], &t3 = w.T[3][i];
  clr(t0);
  clr(t2);
  clr(t3);
  for (size_t b = 0; b < X.outer.size(); b++) {
    const int mb = X.outer[b], NM = X.second[b].size();
    q.n = 0;
    if (!b) q.add(row);
    Row rb = mrow[mb] * row;
    q.add(rb);
    for (int m = 0; m < NM; m++) {
      Row rm = mrow[X.second[b][m]] * rb;
      q.add(rm);
      for (int n : X.third[b][m]) q.add(mrow[n] * rm);
    }
    q.ids(S);
    int k = 0;
    for (; k < LA && k < q.n; k++) q.fetch(S, k);
    k = 0;
    auto next = [&] {
      if (k + LA < q.n) q.fetch(S, k + LA);
      return k++;
    };
    if (!b) {
      loadInto(q, next(), -1, t0);
      memcpy(t1.b, t0.b, DSZ);
    }
    clr(w.R);
    clr(w.R2);
    int j = next();
    loadInto(q, j, mb, t1);
    loadInto(q, j, -1, w.R2);
    for (int m = 0; m < NM; m++) {
      const int mv = X.second[b][m];
      j = next();
      loadInto(q, j, mv, w.R2);
      if (X.third[b][m].empty()) continue;
      clr(w.Q);
      for (int n : X.third[b][m]) loadInto(q, next(), n, w.Q);
      denseOr(minv[mv], w.Q, w.R);
    }
    denseOr(minv[mb], w.R2, t2);
    denseOr(minv[mb], w.R, t3);
  }
  orInto(t2, t1);
  orInto(t3, t2);
}
// Exact S_{LAST-1} (left in w.T[HOPS-1]) on all rows of a block.  A word of at most HOPS-1 moves is split into its first moves on the axis,
// c of them, which lead to another row of the block, and the rest, which T_{HOPS-1-c} of that row takes care of.
static void blockTop(const Axis& X, const RowStore& S, const Row* rows, Scratch& w) {
  for (int i = 0; i < X.n; i++)
    if (HOPS == 3) words2(X, S, rows[i], i, w);
    else words3(X, S, rows[i], i, w);
  for (int i = 0; i < X.n; i++)
    for (int c = 1; c < HOPS; c++)
      for (auto& p : X.pull[c][i]) denseOr(X.dp[p.z], w.T[HOPS - 1 - c][p.j], w.T[HOPS - 1][i]);
}
static inline void blockCover(const Axis& X, Scratch& w, int i) {
  memcpy(w.cover.b, w.T[HOPS - 1][i].b, DSZ);
  for (auto& p : X.pull[1][i]) denseOr(X.dp[p.z], w.T[HOPS - 1][p.j], w.cover);
}  // C_X(p_i)
static inline const Dense& blockLayer(const Axis& X, Scratch& w, int k, int i) {
  if (k == HOPS - 1) return w.T[k][i];
  memcpy(w.layer.b, w.T[k][i].b, DSZ);
  for (int c = 1; c <= k; c++)
    for (auto& p : X.pull[c][i]) denseOr(X.dp[p.z], w.T[k - c][p.j], w.layer);
  return w.layer;
}  // S_{BALL+k}(p_i), 1 <= k < HOPS, after blockTop

// Literal version of "step B" for one canonical row: all rows within K moves, K synchronous pulls, all 29 moves,
// scalar canonicalisation, plain lists.  Slow; used only to check the block method.  out[j] = S_{A+j}(row).
static void referencePull(const RowStore& S, u32 id, int K, vector<vector<u16>>& out) {
  u8 p0[12];
  unpack48(rkey[id], p0);
  vector<u64> rows{rowkey(p0)};
  unordered_map<u64, int> ix{{rows[0], 0}};
  vector<size_t> end{1};
  vector<vector<pair<int, u8>>> nb;
  const int M = mvs.size();
  for (int k = 0; k < K; k++) {
    size_t a = nb.size(), b = rows.size();
    nb.resize(b);
    for (size_t i = a; i < b; i++)
      for (auto& m : mvs) {
        u8 p[12], o[12];
        unrow(rows[i], p);
        for (int x = 0; x < 12; x++) o[m.L[x]] = m.H[p[x]];
        int g;
        u64 r = rowcanonSlow(o, g);
        auto it = ix.emplace(r, (int)rows.size());
        if (it.second) rows.push_back(r);
        nb[i].push_back({it.first->second, (u8)g});
      }
    end.push_back(rows.size());
  }
  vector<vector<u16>> sp(rows.size());
  u16 tmp[NC];
  for (size_t i = 0; i < rows.size(); i++) {
    u32 len;
    const u8* d = S.row(probe(rows[i], slotOf(rows[i])), len);
    u32 n = decodeRow(d, len, tmp);
    sp[i].assign(tmp, tmp + n);
  }
  out.clear();
  out.push_back(sp[0]);
  for (int j = 1; j <= K; j++) {
    size_t n = end[K - j];
    vector<vector<u16>> o(n);
    vector<u64> bm(NW);
    for (size_t i = 0; i < n; i++) {
      fill(bm.begin(), bm.end(), 0);
      for (u16 c : sp[i]) bm[c >> 6] |= 1ull << (c & 63);
      for (int m = 0; m < M; m++) {
        const u16 *x = si[nb[i][m].second].data(), *y = ci_[m].data();
        for (u16 c : sp[nb[i][m].first]) {
          int e = y[x[c]];
          bm[e >> 6] |= 1ull << (e & 63);
        }
      }
      for (int w = 0; w < NW; w++)
        for (u64 z = bm[w]; z; z &= z - 1) o[i].push_back(w * 64 + __builtin_ctzll(z));
    }
    for (size_t i = 0; i < n; i++) sp[i].swap(o[i]);
    out.push_back(sp[0]);
  }
}
static void toLin(const vector<u16>& v, Lin& l) {
  memset(l.w, 0, sizeof l.w);
  for (u16 c : v) l.w[c >> 6] |= 1ull << (c & 63);
}

// Compare the block method with the literal one, on whole rows: S_{A+1} .. S_{A+HOPS-1}, and C_UD u C_RL u C_FB = S_{A+HOPS}.
static vector<u32> sampleRows(int nr, int ns, u64 seed) {
  mt19937_64 rng(seed);
  vector<u32> v;
  for (int i = 0; i < nr; i++) v.push_back(rng() % NROWS);
  vector<u32> s;
  for (u32 i = 0; i < NROWS; i++)
    if (stabN[i] > 1) s.push_back(i);
  shuffle(s.begin(), s.end(), rng);
  stable_sort(s.begin(), s.end(), [](u32 a, u32 b) { return stabN[a] > stabN[b]; });
  for (int i = 0; i < ns / 2; i++) v.push_back(s[i]);
  for (int i = 0; i < ns - ns / 2; i++) v.push_back(s[rng() % s.size()]);
  return v;
}
static const char* foldName() { return HOPS == 4 ? "quadruple" : "triple"; }
static void checkBlocks(const Axis& XU, const Axis& XF, const RowStore& S, int A, const vector<u32>& sample, bool times) {
  vector<unique_ptr<Scratch>> W(T);
  for (auto& w : W) w.reset(new Scratch);
  vector<double> tb(T, 0), tr(T, 0), fill(HOPS + 1, 0), un(3, 0);
  mutex mu;
  double mn = 2, mx = 0;
  int nsym = 0;
  par(sample.size(), 1, [&](size_t a, size_t b, int t) {
    Scratch& w = *W[t];
    for (size_t s = a; s < b; s++) {
      u32 id = sample[s];
      double t0 = el();
      vector<vector<u16>> ref;
      referencePull(S, id, HOPS, ref);
      double t1 = el();
      tr[t] += t1 - t0;
      Lin x, y, un1, un2;
      vector<Lin> want(HOPS + 1);
      for (int j = 1; j <= HOPS; j++) toLin(ref[j], want[j]);
      memset(un1.w, 0, sizeof un1.w);
      u32 left[3] = {0, 0, 0};
      for (int ty = 0; ty < 3; ty++) {
        const Axis& X = ty == 2 ? XF : XU;
        int fr = ty == 1 ? swSym : idSym;
        Row r0 = rowOfKey(rkey[id]);
        if (ty == 1) r0 = symRow(fr, r0);
        Row rows[32];
        for (int i = 0; i < X.n; i++) rows[i] = X.rop[i] * r0;
        t0 = el();
        blockTop(X, S, rows, w);
        if (ty < 2) tb[t] += el() - t0;
        const u16* back = si[fr].data();
        for (int j = 1; j < HOPS; j++) {
          toLin(blockLayer(X, w, j, 0), x);
          permLin(x, back, y);
          CHECK(!memcmp(y.w, want[j].w, 8 * NW), "S_%d differs from the literal pull (row %u, axis type %d)", A + j, id, ty);
        }
        blockCover(X, w, 0);
        toLin(w.cover, x);
        permLin(x, back, y);
        for (int i = 0; i < NW; i++) un1.w[i] |= y.w[i];
        un2 = un1;
        complementLin(un2);
        left[ty] = popc(un2);
      }
      CHECK(!memcmp(un1.w, want[HOPS].w, 8 * NW), "S_%d differs from the literal pull (row %u)", A + HOPS, id);
      lock_guard<mutex> g(mu);
      nsym += stabN[id] > 1;
      for (int j = 0; j <= HOPS; j++) fill[j] += ref[j].size();
      for (int j = 0; j < 3; j++) un[j] += left[j];
      double f = (double)left[2] / NC;
      mn = min(mn, f);
      mx = max(mx, f);
    }
  });
  double n = sample.size() * (double)NC;
  printf("block method = literal %s pull on %zu whole rows (%d with symmetry), depths %d..%d  (%.0fs)\n", foldName(), sample.size(), nsym, A + 1,
         A + HOPS, el());
  if (times) {
    double b = 0, r = 0;
    for (double v : tb) b += v;
    for (double v : tr) r += v;
    string f;
    char b1[64];
    for (int j = 0; j <= HOPS; j++) {
      snprintf(b1, sizeof b1, "  S_%d %.*f%%", A + j, j ? 3 : 4, 100 * fill[j] / n);
      f += b1;
    }
    printf("  mean fill%s;  uncovered after UD %.3f%%, +RL %.3f%%, +FB %.4f%% (rows %.4f%% .. %.3f%%)\n", f.c_str(), 100 * un[0] / n, 100 * un[1] / n,
           100 * un[2] / n, 100 * mn, 100 * mx);
    printf("  block method %.1f us per row of S_%d (thread time), literal pull %.1f ms per row of S_%d\n", 1e6 * b / (2 * XU.n * sample.size()),
           A + HOPS - 1, 1e3 * r / sample.size(), A + HOPS);
  }
}

//====================================================================================================== coded records and bucket files
// Record = 8-byte header (row id : 24 bits, element count : 15, k : 4, payload bytes : 13) + Rice code of the gaps with parameter k.
static inline u64 head(const u8* r) {
  u64 h;
  memcpy(&h, r, 8);
  return h;
}
static inline u32 recId(const u8* r) { return head(r) & 0xFFFFFF; }
static inline u32 recCount(const u8* r) { return head(r) >> 24 & 0x7FFF; }
static inline u32 recSize(const u8* r) { return 8 + (head(r) >> 43); }
static const int RECMAX = 4400;  // enough for any record plus the 8 bytes a decoder may read past the end
static size_t packRow(u32 id, const Lin& a, u32 n, u8* o) {
  int k = 0;
  if (n)
    while (k < 14 && (double)(2 << k) <= 0.6931 * NC / n) k++;
  u8* q = o + 8;
  u64 b = 0;
  int nb = 0;
  u32 prev = ~0u;
  auto put = [&](u64 v, int len) {
    b |= v << nb;
    nb += len;
    memcpy(q, &b, 8);
    int by = nb >> 3;
    q += by;
    b >>= by * 8;
    nb &= 7;
  };
  forBits(a, [&](u32 c) {
    u32 v = c - prev - 1, x = v >> k;
    prev = c;
    while (x >= 32) {
      put(0xFFFFFFFFull, 32);
      x -= 32;
    }
    put(((1ull << x) - 1) | (u64)(v & ((1u << k) - 1)) << (x + 1), x + 1 + k);
  });
  if (nb) *q++ = (u8)b;
  u64 by = q - o - 8;
  CHECK(by + 24 < RECMAX && by < 8192, "record of %llu bytes", by);
  u64 h = id | (u64)n << 24 | (u64)k << 39 | by << 43;
  memcpy(o, &h, 8);
  return 8 + by;
}
template<class F> static inline void unpackRow(const u8* r, F f) {  // reads up to 8 bytes past the record
  u64 h = head(r), bp = 0;
  u32 n = h >> 24 & 0x7FFF, k = h >> 39 & 15, pos = ~0u;
  const u8* p = r + 8;
  while (n--) {
    u32 x = 0;
    u64 w;
    int z;
    for (;;) {
      memcpy(&w, p + (bp >> 3), 8);
      w >>= bp & 7;
      z = __builtin_ctzll(~w | 1ull << 57);
      if (z < 57) break;
      bp += 57;
      x += 57;
    }  // 57 valid bits
    x += z;
    bp += z + 1;
    if (z + 1 + (int)k <= 57) w >>= z + 1;
    else {
      memcpy(&w, p + (bp >> 3), 8);
      w >>= bp & 7;
    }
    bp += k;
    pos += (x << k | (u32)(w & ((1u << k) - 1))) + 1;
    f(pos);
  }
}
static inline void recToLin(const u8* r, Lin& l) {
  memset(l.w, 0, sizeof l.w);
  unpackRow(r, [&](u32 c) { l.w[c >> 6] |= 1ull << (c & 63); });
}
static inline void andInto(Lin& a, const Lin& b) {
  for (int i = 0; i < NW; i++) a.w[i] &= b.w[i];
}

static void checkCodec() {  // round trip on sets of every density
  mt19937_64 rng(5);
  u8 buf[RECMAX + 16];
  for (int t = 0; t < 20000; t++) {
    Lin a, b;
    memset(a.w, 0, sizeof a.w);
    double p = t < 40 ? t / 39.0 : pow(10, -4.6 * (rng() % 1000) / 999.0);
    u64 th = p >= 1 ? ~0ull : (u64)(p * 1.8446744073709551e19);
    int from = rng() % 3 ? 0 : rng() % NC;
    for (int c = from; c < NC; c++)
      if (rng() <= th && p > 0) a.w[c >> 6] |= 1ull << (c & 63);
    if (t % 5 == 0) a.w[NW - 1] |= 1ull << ((NC - 1) & 63);
    u32 n = popc(a), id = rng() % NROWS;
    memset(buf, 0xA5, sizeof buf);
    size_t s = packRow(id, a, n, buf);
    memset(buf + s, t & 1 ? 0xFF : 0, 16);
    recToLin(buf, b);
    CHECK(!memcmp(a.w, b.w, 8 * NW) && recId(buf) == id && recCount(buf) == n && recSize(buf) == s, "record codec");
  }
}

static string workDir;
static atomic<long long> diskNow(0), diskPeak(0);
static double freeDisk() {
  struct statvfs s;
  CHECK(!statvfs(workDir.c_str(), &s), "statvfs");
  return (double)s.f_bavail * s.f_frsize;
}
// Append-only files.  Temporary ones are unlinked at once, so nothing is left behind.  In a resumable run they keep their names, and a file that has
// been read back is deleted only after the next checkpoint, so that the previous one stays valid until then.
struct Buckets {
  struct B {
    mutex mu;
    vector<u8> buf;
    int fd = -1;
    u64 sz = 0;
  };
  vector<unique_ptr<B>> b;
  string name;
  atomic<u64> total{0};
  vector<int> spent;  // files read back but not deleted yet
  u64 spentBytes = 0;
  static const size_t CAP = 1 << 19;
  static const u64 GONE = ~0ull;  // the size of a file that has been read back
  static string path(const string& nm, int i) {
    char s[16];
    snprintf(s, sizeof s, ".%03d", i);
    return workDir + "/" + nm + s;
  }
  void open(const string& nm, int n, bool keep, const u64* old = nullptr) {  // old = the sizes in the checkpoint; anything written later is cut off
    name = nm;
    for (int i = 0; i < n; i++) {
      b.emplace_back(new B);
      B& x = *b[i];
      string p = path(nm, i);
      if (old && old[i] == GONE) {
        unlink(p.c_str());
        continue;
      }
      x.buf.reserve(CAP + 16384);
      x.fd = ::open(p.c_str(), O_RDWR | O_CREAT | (old ? 0 : O_TRUNC), 0600);
      CHECK(x.fd >= 0, "cannot open %s", p.c_str());
      fcntl(x.fd, F_NOCACHE, 1);
      if (old) {
        struct stat st;
        CHECK(!fstat(x.fd, &st) && (u64)st.st_size >= old[i] && !ftruncate(x.fd, old[i]), "%s is shorter than the checkpoint says", p.c_str());
        x.sz = old[i];
        diskNow += old[i];
        total += old[i];
      }
      if (!keep && !SAVE) unlink(p.c_str());
    }
  }
  void flush(B& x, bool all) {
    size_t n = all ? x.buf.size() : x.buf.size() & ~(size_t)16383, a = 0;
    while (a < n) {
      ssize_t w = pwrite(x.fd, x.buf.data() + a, n - a, x.sz + a);
      CHECK(w > 0, "write failed (disk full?)");
      a += w;
    }
    x.sz += n;
    x.buf.erase(x.buf.begin(), x.buf.begin() + n);
    long long d = diskNow += n;
    if (d > diskPeak) diskPeak = d;
    total += n;
  }
  void add(int i, const u8* p, size_t n) {
    B& x = *b[i];
    lock_guard<mutex> g(x.mu);
    if (x.buf.size() + n > CAP) flush(x, false);
    x.buf.insert(x.buf.end(), p, p + n);
  }
  static u8* readAll(int fd, size_t n) {
    u8* p = bigAlloc(n + 64);
    size_t a = 0;
    while (a < n) {
      ssize_t r = pread(fd, p + a, min<size_t>(n - a, 1 << 26), a);
      CHECK(r > 0, "read failed");
      a += r;
    }
    return p;
  }
  u8* take(int i, size_t& n) {  // read back and delete
    B& x = *b[i];
    flush(x, true);
    n = x.sz;
    u8* p = readAll(x.fd, n);
    close(x.fd);
    x.fd = -1;
    vector<u8>().swap(x.buf);
    spent.push_back(i);
    spentBytes += n;
    if (!SAVE) drop();
    return p;
  }
  void drop() {
    for (int i : spent)
      if (SAVE) unlink(path(name, i).c_str());
    diskNow -= spentBytes;
    spentBytes = 0;
    spent.clear();
  }
  vector<u64> sizes(int n) {  // for a checkpoint: everything added so far goes to disk
    vector<u64> s(n, 0);
    for (size_t i = 0; i < b.size(); i++) {
      B& x = *b[i];
      if (x.fd < 0) {
        s[i] = GONE;
        continue;
      }
      flush(x, true);
      CHECK(!fsync(x.fd), "fsync");
      s[i] = x.sz;
    }
    return s;
  }
  void finish() {
    for (auto& x : b) {
      flush(*x, true);
      CHECK(!fsync(x->fd) && !close(x->fd), "fsync/close");
      x->fd = -1;
      vector<u8>().swap(x->buf);
    }
  }
};
static void freeBig(u8* p, size_t n) { munmap(p, n + 64); }

//====================================================================================================== step B: the two passes
// Blocks up to symmetry.  UD: "of" is indexed by 2*row + type, type 0 = the block along the UD axis of the canonical row, 1 = along RL.  FB: by row.
static void mkVertices(const Axis& X, vector<u32>& of, vector<u32>& base) {
  const u32 ty = X.ax == 1 ? 2 : 1;
  of.assign((size_t)ty * NROWS, ~0u);
  base.clear();
  vector<int> gs;
  for (u32 code = 0; code < ty * NROWS; code++)
    if (of[code] == ~0u) {
      u32 v = base.size();
      base.push_back(code);
      Row r0 = rowOfKey(rkey[code / ty]);
      if (ty == 2 && (code & 1)) r0 = symRow(swSym, r0);
      u64 k[32], s[32];
      Row p[32];
      auto mark = [&](u32 c) {
        CHECK(of[c] == ~0u || of[c] == v, "a row lies in two blocks of one kind");
        of[c] = v;
      };
      for (int i = 0; i < X.n; i++) {
        p[i] = X.rop[i] * r0;
        k[i] = canonRow(p[i]);
        s[i] = slotOf(k[i] >> 24);
        __builtin_prefetch(ht + s[i]);
      }
      for (int i = 0; i < X.n; i++) {
        u32 id = probe(k[i] >> 24, s[i]);
        if (ty == 1) mark(id);
        else if (stabN[id] == 1) mark(2 * id + sy[k[i] & 15].ax);
        else {
          allSyms(p[i], k[i] >> 16, gs);
          for (int g : gs) mark(2 * id + sy[g].ax);
        }
      }
      CHECK(of[code] == v, "block does not contain its base row");
    }
  for (u32 x : of) CHECK(x != ~0u, "row without a block");
  printf("%s blocks: %zu  (%.0fs)\n", ty == 2 ? "UD/RL" : "FB", base.size(), el());
}
struct Member {
  int i, ng;
  u32 id, code;
  bool both;
  u8 gs[16];
};  // row i of the block; gs = all symmetries taking it to canonical row id
static int members(const Axis& X, const Row* rows, Member* M, vector<int>& gs) {
  int n = 0;
  for (int i = 0; i < X.n; i++) {
    u64 k = canonRow(rows[i]);
    Member& m = M[n];
    m.i = i;
    m.id = rowId(k >> 16);
    if (stabN[m.id] == 1) {
      m.ng = 1;
      m.gs[0] = k & 15;
    } else {
      allSyms(rows[i], k >> 16, gs);
      m.ng = gs.size();
      CHECK(m.ng == stabN[m.id], "stabilizer order");
      for (int j = 0; j < m.ng; j++) m.gs[j] = gs[j];
    }
    bool t[2] = {false, false};
    for (int j = 0; j < m.ng; j++) t[sy[m.gs[j]].ax] = true;
    if (X.ax == 2) {
      m.both = true;
      m.code = m.id;
    } else {
      m.both = t[0] && t[1];
      m.code = 2 * m.id + !t[0];
    }
    bool dup = false;
    for (int j = 0; j < n; j++) dup |= M[j].code == m.code;
    if (!dup) n++;
  }
  return n;
}
// columns of the canonical row that the block's axis does not reach; a row with symmetries is reached if any of its images is
static inline void uncovered(const Member& m, const Dense& cover, Lin& x) {
  Lin a, y;
  toLin(cover, a);
  complementLin(a);
  permLin(a, sc[m.gs[0]].data(), x);
  for (int j = 1; j < m.ng; j++) {
    permLin(a, sc[m.gs[j]].data(), y);
    andInto(x, y);
  }
}

// Mean record sizes and speed of both passes, from the blocks of n random rows.
struct Forecast {
  double x, y, z, upsU, upsF;
};
static Forecast forecast(const Axis& XU, const Axis& XF, const RowStore& S, int n) {
  vector<unique_ptr<Scratch>> W(T);
  for (auto& w : W) w.reset(new Scratch);
  mt19937_64 rng(31);
  vector<u32> id(n);
  for (u32& i : id) i = rng() % NROWS;
  vector<array<Lin, 3>> un(n);
  double tm[3];
  for (int ty = 0; ty < 3; ty++) {
    const Axis& X = ty == 2 ? XF : XU;
    double t0 = el();
    par(n, 4, [&](size_t a, size_t b, int t) {
      Scratch& w = *W[t];
      Row rows[32];
      for (size_t s = a; s < b; s++) {
        Row r0 = rowOfKey(rkey[id[s]]);
        if (ty == 1) r0 = symRow(swSym, r0);
        for (int i = 0; i < X.n; i++) rows[i] = X.rop[i] * r0;
        blockTop(X, S, rows, w);
        for (int i = X.n - 1; i >= 0; i--) blockCover(X, w, i);
        Lin l;
        toLin(w.cover, l);
        complementLin(l);
        permLin(l, si[ty == 1 ? swSym : idSym].data(), un[s][ty]);
      }
    });
    tm[ty] = el() - t0;
  }
  double b[3] = {0, 0, 0}, sq = 0, e[3] = {0, 0, 0};
  u8 rec[RECMAX];
  for (int s = 0; s < n; s++) {
    Lin l = un[s][0], r = un[s][1];
    b[0] += (packRow(0, l, popc(l), rec) + packRow(0, r, popc(r), rec)) / 2.0;
    e[0] += (popc(l) + popc(r)) / 2.0;
    andInto(l, r);
    b[1] += packRow(0, l, popc(l), rec);
    e[1] += popc(l);
    andInto(l, un[s][2]);
    double z = packRow(0, l, popc(l), rec);
    b[2] += z;
    sq += z * z;
    e[2] += popc(l);
  }
  for (int k = 0; k < 3; k++) {
    b[k] /= n;
    e[k] *= 100.0 / n / NC;
  }
  double se = sqrt((sq / n - b[2] * b[2]) / n);
  Forecast F{b[0], b[1], b[2], 64.0 * n / (tm[0] + tm[1]), 8.0 * n / tm[2]};
  printf("forecast from %d random rows: uncovered after one axis %.2f%% (%.0f bytes), two axes %.3f%% (%.0f bytes), all three %.4f%% (%.0f +- %.0f "
         "bytes: %.1f GB for all rows)\n",
         n, e[0], b[0], e[1], b[1], e[2], b[2], se, b[2] * NROWS / 1e9);
  printf("  speed: %.0f rows/s along UD or RL, %.0f along FB, so about %.0f min for step B\n", F.upsU, F.upsF,
         (2.0 * NROWS / F.upsU + NROWS / F.upsF) / 60);
  return F;
}

// Finished step B: shard files res<LAST>.000 .. and the manifest res<LAST>.ok = magic, records, elements, within[0..LAST], checksum.
static string resName() { return "res" + to_string(LAST); }
static string okName() { return workDir + "/" + resName() + ".ok"; }
static u64 magicWord() { return 0x3353454753304D42ull + ((u64)(PLAIN ? 2 : 3) << 16); }  // "BM", the number of the move set, "SGES3"
static u64 manifestSum(const vector<u64>& m) {                               // of all words but the last
  u64 h = m[0];
  for (size_t i = 1; i + 1 < m.size(); i++) {
    h = (h ^ m[i]) * 0x9E3779B97F4A7C15ull;
    h ^= h >> 31;
  }
  return h;
}
static void writeWords(const string& p, vector<u64>& m) {  // the last word becomes the checksum; the file appears complete or not at all
  m.back() = manifestSum(m);
  const string q = p + ".new";
  FILE* f = fopen(q.c_str(), "wb");
  CHECK(f && fwrite(m.data(), 8, m.size(), f) == m.size() && !fflush(f) && !fsync(fileno(f)) && !fclose(f) && !rename(q.c_str(), p.c_str()),
        "cannot write %s", p.c_str());
}
static const int NR1 = 256, NR2 = 96;
static u8* loadShard(int i, size_t& n) {
  string p = Buckets::path(resName(), i);
  int fd = ::open(p.c_str(), O_RDONLY);
  struct stat s;
  CHECK(fd >= 0 && !fstat(fd, &s), "shard %s missing", p.c_str());
  fcntl(fd, F_NOCACHE, 1);
  n = s.st_size;
  u8* q = Buckets::readAll(fd, n);
  close(fd);
  return q;
}
// Checkpoint of an unfinished step B: ck<LAST> = magic, block counts, pass, next range, seconds used, rows finished, counters, sizes of the bucket
// files, |S_{LAST-1}| of every row, checksum.
static string ckName() { return workDir + "/ck" + to_string(LAST); }
static vector<u64> readCheckpoint() {  // empty if there is none
  vector<u64> m;
  FILE* f = SAVE ? fopen(ckName().c_str(), "rb") : nullptr;
  if (!f) return m;
  struct stat s;
  CHECK(!fstat(fileno(f), &s) && s.st_size > 64 && s.st_size % 8 == 0, "bad checkpoint");
  m.resize(s.st_size / 8);
  CHECK(fread(m.data(), 8, m.size(), f) == m.size() && !fclose(f) && m.back() == manifestSum(m), "bad checkpoint");
  return m;
}
static void stepB(const Axis& XU, const Axis& XF, const RowStore& S, const vector<u32>& sample, const Forecast& F) {
  vector<u32> ofU, bU, ofF, bF;
  mkVertices(XU, ofU, bU);
  mkVertices(XF, ofF, bF);
  const u32 VU = bU.size(), VF = bF.size();
  auto rg1 = [&](u32 v) { return (int)((u64)v * NR1 / VU); };
  auto rg2 = [&](u32 v) { return (int)((u64)v * NR2 / VF); };
  auto lo1 = [&](u64 r) { return (u32)((r * VU + NR1 - 1) / NR1); };
  auto lo2 = [&](u64 r) { return (u32)((r * VF + NR2 - 1) / NR2); };
  vector<double> wait(NR1 + 1, 0), fin(NR1 + 1, 0);
  for (u32 i = 0; i < NROWS; i++) {
    int a = rg1(ofU[2 * i]), b = rg1(ofU[2 * i + 1]);
    if (a > b) swap(a, b);
    wait[a]++;
    wait[b]--;
    fin[b]++;
  }
  for (int r = 1; r <= NR1; r++) {
    wait[r] += wait[r - 1];
    fin[r] += fin[r - 1];
  }
  // bytes on disk after range k: rows waiting for their second axis (x each) plus rows already finished (y each)
  auto worst = [&](int from, double x, double y) {
    double w = 0;
    for (int k = from; k < NR1; k++) w = max(w, wait[k] * x + fin[k] * y);
    return w;
  };
  atomic<u8*>* pend = (atomic<u8*>*)bigAlloc((size_t)NROWS * 8);
  u8* const DONE = (u8*)1;
  vector<atomic<u16>> top(NROWS);  // |S_{LAST-1}(row)|, computed three times
  for (auto& x : top) x.store(0xFFFF, memory_order_relaxed);
  auto checkTop = [&](u32 id, u32 n) {
    u16 e = 0xFFFF;
    if (!top[id].compare_exchange_strong(e, n)) CHECK(e == n, "row %u: |S_%d| = %u from one block, %u from another", id, LAST - 1, e, n);
  };
  vector<unique_ptr<Scratch>> W(T);
  for (auto& w : W) w.reset(new Scratch);
  struct alignas(128) Cnt {
    u64 xn = 0, x = 0, xb = 0, y = 0, yb = 0, z = 0;
    u64 n[5] = {0, 0, 0, 0, 0};  // n[k] = states within distance BALL+k
    u64 mx = 0;
  };
  const int NCNT = 12;
  static_assert(offsetof(Cnt, mx) == 8 * (NCNT - 1), "counters");
  vector<Cnt> C(T);
  auto sum = [&] {
    Cnt s;
    for (auto& c : C) {
      s.xn += c.xn;
      s.x += c.x;
      s.xb += c.xb;
      s.y += c.y;
      s.yb += c.yb;
      s.z += c.z;
      for (int k = 0; k < 5; k++) s.n[k] += c.n[k];
      s.mx = max(s.mx, c.mx);
    }
    return s;
  };
  atomic<u32> done(0);
  vector<vector<u8*>> arena(T);
  auto index = [&](u8* p, size_t n) {
    for (size_t a = 0; a < n;) {
      u32 id = recId(p + a);
      CHECK(id < NROWS && a + recSize(p + a) <= n, "corrupt bucket");
      CHECK(!pend[id].load(), "row %u stored twice", id);
      pend[id] = p + a;
      a += recSize(p + a);
    }
  };
  Buckets B1, B2, R;
  //---- checkpoints
  static_assert(NROWS % 4 == 0 && sizeof(atomic<u16>) == 2, "layout of the checkpoint");
  const vector<u64> ck = readCheckpoint();
  const size_t HEAD = 7;  // words before the counters
  int pass = 1, r0 = 0;
  const u64 *o1 = nullptr, *o2 = nullptr, *oR = nullptr;
  if (!ck.empty()) {
    CHECK(ck.size() == HEAD + NCNT + NR1 + 2 * NR2 + NROWS / 4 + 1 && ck[0] == magicWord() + 1 && ck[1] == VU && ck[2] == VF,
          "the checkpoint belongs to another search");
    pass = ck[3];
    r0 = ck[4];
    before = ck[5];
    done = ck[6];
    memcpy((void*)&C[0], &ck[HEAD], 8 * NCNT);
    o1 = &ck[HEAD + NCNT];
    o2 = o1 + NR1;
    if (pass == 2) oR = o2 + NR2;
    memcpy((void*)top.data(), o2 + 2 * NR2, 2 * (size_t)NROWS);
    printf("continuing after %.0f s of an earlier run: pass %d, %d ranges done, rows finished %u\n", before, pass, r0, (u32)done);
  } else unlink(okName().c_str());
  double saved = el();
  auto save = [&](int ps, int range) {  // ranges below "range" of pass ps are done
    double t = el();
    Cnt s = sum();
    vector<u64> m{magicWord() + 1, VU, VF, (u64)ps, (u64)range, (u64)(before + t), done};
    m.insert(m.end(), (const u64*)&s, (const u64*)&s + NCNT);
    for (auto& v : {B1.sizes(NR1), B2.sizes(NR2), R.sizes(NR2)}) m.insert(m.end(), v.begin(), v.end());
    const size_t a = m.size();
    m.resize(a + NROWS / 4 + 1);
    memcpy(&m[a], (const void*)top.data(), 2 * (size_t)NROWS);
    writeWords(ckName(), m);
    B1.drop();
    B2.drop();
    saved = el();
    printf("  saved: pass %d, %d ranges done  (%.1fs)\n", ps, range, saved - t);
  };
  auto due = [&] { return SAVE && (el() - saved > SAVE || B1.spentBytes + B2.spentBytes > SAVE_BYTES); };
  //---- pass 1: UD and RL
  B1.open("x" + to_string(LAST), NR1, false, o1);
  B2.open("y" + to_string(LAST), NR2, false, o2);
  const double spare = DISK_RESERVE + (SAVE ? SAVE_BYTES : 0);
  if (pass == 1) {
    double need = worst(r0, F.x, F.y), fr = freeDisk();
    printf("temporary files in %s: %.1f GB at worst, %.1f GB free\n", workDir.c_str(), need / 1e9, fr / 1e9);
    CHECK(fr + diskNow - need > spare, "not enough disk space");
  }
  double t0 = el();
  for (int r = pass == 1 ? r0 : NR1; r < NR1; r++) {
    size_t nb;
    u8* bk = B1.take(r, nb);
    index(bk, nb);
    par(lo1(r + 1) - lo1(r), 2, [&](size_t a, size_t b, int t) {
      Scratch& w = *W[t];
      Cnt& c = C[t];
      Member M[32];
      vector<int> gs;
      Row rows[32];
      Lin x, y;
      u8 rec[RECMAX];
      auto finish = [&](u32 id) {
        u32 n = popc(x);
        size_t s = packRow(id, x, n, rec);
        B2.add(rg2(ofF[id]), rec, s);
        c.y += n;
        c.yb += s;
        done++;
      };
      for (size_t v = lo1(r) + a; v < lo1(r) + b; v++) {
        Row r0 = rowOfKey(rkey[bU[v] / 2]);
        if (bU[v] & 1) r0 = symRow(swSym, r0);
        for (int i = 0; i < XU.n; i++) rows[i] = XU.rop[i] * r0;
        blockTop(XU, S, rows, w);
        int nm = members(XU, rows, M, gs);
        for (int j = 0; j < nm; j++) {
          const Member& m = M[j];
          checkTop(m.id, popc(w.T[HOPS - 1][m.i]));
          blockCover(XU, w, m.i);
          uncovered(m, w.cover, x);
          if (m.both) {
            finish(m.id);
            continue;
          }
          int r2 = rg1(ofU[m.code ^ 1]);
          if (r2 < r) {
            u8* p = pend[m.id].exchange(DONE);
            CHECK(p && p != DONE, "row %u: first half missing", m.id);
            recToLin(p, y);
            andInto(x, y);
            finish(m.id);
            continue;
          }
          u32 n = popc(x);
          size_t s = packRow(m.id, x, n, rec);
          c.xn++;
          c.x += n;
          c.xb += s;
          if (r2 > r) {
            B1.add(r2, rec, s);
            continue;
          }
          u8 *q = (u8*)malloc(s + 16), *e = nullptr;
          memcpy(q, rec, s);
          if (pend[m.id].compare_exchange_strong(e, q)) arena[t].push_back(q);
          else {
            free(q);
            CHECK(e != DONE, "row %u finished twice", m.id);
            recToLin(e, y);
            andInto(x, y);
            pend[m.id] = DONE;
            finish(m.id);
          }
        }
      }
    });
    freeBig(bk, nb);
    for (auto& v : arena) {
      for (u8* p : v) free(p);
      v.clear();
    }
    if (r % 16 == 15 || r == 3) {
      const Cnt c = sum();
      const double xn = c.xn, dn = max<double>(1, done), need = worst(r, c.xb / xn, c.yb / dn), fr = freeDisk();
      printf("  pass 1: %3d/%d  rows finished %u  mean uncovered %.2f%% after one axis, %.2f%% after two  disk %.1f GB now, %.1f GB at worst, %.0f "
             "GB free  %.0fs, about %.0fs left  [%.2f GB]\n",
             r + 1, NR1, (u32)done, 100 * c.x / xn / NC, 100 * c.y / dn / NC, diskNow / 1e9, need / 1e9, fr / 1e9, el() - t0,
             (el() - t0) / (r + 1 - r0) * (NR1 - r - 1), footprint() / 1e9);
      CHECK(fr + diskNow - need > spare, "not enough disk space: need %.1f GB, free %.1f GB", need / 1e9, (fr + diskNow) / 1e9);
    }
    if (r + 1 < NR1 && due()) save(1, r + 1);
  }
  //---- pass 2: FB
  R.open(resName(), NR2, true, oR);
  if (pass == 1) {
    CHECK(done == NROWS, "pass 1 finished %u rows", (u32)done);
    for (u32 i = 0; i < NROWS; i++) pend[i] = nullptr;
    done = 0;
    r0 = 0;
    printf("pass 1 done: every row intersected over UD and RL  (%.0fs)\n", el());
    if (SAVE) save(2, 0);
  }
  t0 = el();
  for (int r = r0; r < NR2; r++) {
    size_t nb;
    u8* bk = B2.take(r, nb);
    index(bk, nb);
    par(lo2(r + 1) - lo2(r), 8, [&](size_t a, size_t b, int t) {
      Scratch& w = *W[t];
      Cnt& c = C[t];
      Member M[32];
      vector<int> gs;
      Row rows[8];
      Lin x, y;
      u8 rec[RECMAX];
      for (size_t v = lo2(r) + a; v < lo2(r) + b; v++) {
        Row r0 = rowOfKey(rkey[bF[v]]);
        for (int i = 0; i < XF.n; i++) rows[i] = XF.rop[i] * r0;
        blockTop(XF, S, rows, w);
        int nm = members(XF, rows, M, gs);
        for (int j = 0; j < nm; j++) {
          const Member& m = M[j];
          checkTop(m.id, popc(w.T[HOPS - 1][m.i]));
          blockCover(XF, w, m.i);
          uncovered(m, w.cover, x);
          u8* p = pend[m.id].exchange(DONE);
          CHECK(p && p != DONE, "row %u missing in pass 2", m.id);
          recToLin(p, y);
          andInto(x, y);
          if (stabN[m.id] > 1) {
            allSyms(rowOfKey(rkey[m.id]), rkey[m.id], gs);
            for (int g : gs) {
              permLin(x, sc[g].data(), y);
              CHECK(!memcmp(x.w, y.w, 8 * NW), "row %u not closed under its stabilizer", m.id);
            }
          }
          u32 n = popc(x);
          u64 wt = 64 / stabN[m.id];
          for (int k = 1; k < HOPS; k++) c.n[k] += wt * popc(blockLayer(XF, w, k, m.i));
          c.n[HOPS] += wt * (NC - n);
          c.z += n;
          c.mx = max<u64>(c.mx, n);
          size_t s = packRow(m.id, x, n, rec);
          R.add(r, rec, s);
          done++;
        }
      }
    });
    freeBig(bk, nb);
    if (r % 12 == 11 || r == 1)
      printf("  pass 2: %3d/%d  rows finished %u  disk %.1f GB  %.0fs, about %.0fs left  [%.2f GB]\n", r + 1, NR2, (u32)done, diskNow / 1e9,
             el() - t0, (el() - t0) / (r + 1 - r0) * (NR2 - r - 1), footprint() / 1e9);
    if (r + 1 < NR2 && due()) save(2, r + 1);
  }
  CHECK(done == NROWS, "pass 2 finished %u rows", (u32)done);
  R.finish();
  munmap((void*)pend, (size_t)NROWS * 8);
  const Cnt sm = sum();
  const u64 z = sm.z;
  for (int k = 1; k <= HOPS; k++) report(BALL + k, sm.n[k], k == HOPS - 1 ? "blocks, same row counts from three different blocks" : "blocks");
  printf("unresolved after depth %d: %llu row slots, %.2f GB; fullest row %.3f%% unresolved; disk peak %.1f GB\n", LAST, z, R.total / 1e9,
         100.0 * sm.mx / NC, diskPeak / 1e9);
  // the finished files against the literal pull
  unordered_map<u32, Lin> smp;
  for (u32 id : sample) smp[id];
  size_t found = 0;
  for (int i = 0; i < NR2; i++) {
    size_t n;
    u8* p = loadShard(i, n);
    for (size_t a = 0; a < n; a += recSize(p + a)) {
      auto it = smp.find(recId(p + a));
      if (it == smp.end()) continue;
      recToLin(p + a, it->second);
      found++;
    }
    freeBig(p, n);
  }
  CHECK(found == smp.size(), "%zu of %zu sample rows in the shards", found, smp.size());
  atomic<int> bad(0);
  par(sample.size(), 1, [&](size_t a, size_t b, int) {
    for (size_t i = a; i < b; i++) {
      vector<vector<u16>> ref;
      referencePull(S, sample[i], HOPS, ref);
      Lin x;
      toLin(ref[HOPS], x);
      complementLin(x);
      if (memcmp(x.w, smp.at(sample[i]).w, 8 * NW) || top[sample[i]] != ref[HOPS - 1].size()) bad++;
    }
  });
  CHECK(!bad, "%d sample rows differ from the literal %s pull", (int)bad, foldName());
  printf("final unresolved sets equal the literal %s pull on %zu sample rows  (%.0fs)\n", foldName(), sample.size(), el());
  vector<u64> m{magicWord(), NROWS, z};
  m.insert(m.end(), within.begin(), within.begin() + LAST + 1);
  m.push_back(0);
  writeWords(okName(), m);
  unlink(ckName().c_str());
  B2.drop();
}

//====================================================================================================== steps C and D
struct Pool {  // per-thread arenas for coded rows
  static const size_t CH = 1 << 22;
  vector<vector<u8*>> ch;
  vector<size_t> used;
  Pool() : ch(T), used(T, 0) {}
  const u8* put(int t, u32 id, const vector<u16>& v) {
    Lin l;
    toLin(v, l);
    u8 b[RECMAX];
    size_t s = packRow(id, l, v.size(), b);
    if (ch[t].empty() || used[t] + s + 16 > CH) {
      ch[t].push_back((u8*)malloc(CH));
      CHECK(ch[t].back(), "malloc");
      used[t] = 0;
    }
    u8* o = ch[t].back() + used[t];
    memcpy(o, b, s);
    used[t] += s;
    return o;
  }
  void clear() {
    for (auto& v : ch) {
      for (u8* p : v) free(p);
      v.clear();
    }
  }
};
// Keep the columns c of row i for which m(i,c) is unresolved, for every move m whose target row is loaded (target[row] != null).
static void survivors(u32 i, const vector<const u8*>& target, vector<u16>& cur) {
  Row r = rowOfKey(rkey[i]);
  Lin l;
  for (size_t m = 0; m < mm.size() && !cur.empty(); m++) {
    u64 k = canonRow(mrow[m] * r);
    const u8* o = target[rowId(k >> 16)];
    if (!o) continue;
    recToLin(o, l);
    const u16 *x = mm[m].col.data(), *y = sc[k & 15].data();
    size_t n = 0;
    for (u16 c : cur) {
      u32 e = y[x[c]];
      if (l.w[e >> 6] >> (e & 63) & 1) cur[n++] = c;
    }
    cur.resize(n);
  }
}
static vector<u16> columnsOf(const u8* rec) {
  vector<u16> v;
  unpackRow(rec, [&](u32 c) { v.push_back(c); });
  return v;
}

static int tailSearch() {
  vector<u64> mf(LAST + 5);
  FILE* f = fopen(okName().c_str(), "rb");
  CHECK(f && fread(mf.data(), 8, mf.size(), f) == mf.size() && !fclose(f), "no finished step B in %s", workDir.c_str());
  CHECK(mf[0] == magicWord() && mf[1] == NROWS && mf.back() == manifestSum(mf), "bad manifest");
  const u64 elements = mf[2];
  if ((int)within.size() <= LAST) within.assign(mf.begin() + 3, mf.end() - 1);
  struct Blob {
    u8* p;
    size_t n;
    vector<const u8*> rec;
  };
  auto load = [&](int i) {
    Blob b;
    b.p = loadShard(i, b.n);
    for (size_t a = 0; a < b.n; a += recSize(b.p + a)) {
      CHECK(recId(b.p + a) < NROWS && a + recSize(b.p + a) <= b.n, "corrupt shard %d", i);
      b.rec.push_back(b.p + a);
    }
    return b;
  };
  u64 total = 0;
  for (int i = 0; i < NR2; i++) {
    struct stat s;
    string p = Buckets::path(resName(), i);
    CHECK(!stat(p.c_str(), &s), "shard %s missing", p.c_str());
    total += s.st_size;
  }
  // Rows whose states are followed from one layer to the next, to print examples of every depth.
  mt19937_64 rng(2024);
  vector<pair<u32, vector<u16>>> watch;
  auto examples = [&](int d, const vector<const u8*>& now) {
    int left = 8;
    for (auto& w : watch) {
      vector<u16> b = columnsOf(now[w.first]), gone;
      set_difference(w.second.begin(), w.second.end(), b.begin(), b.end(), back_inserter(gone));
      if (gone.empty() || !left) continue;
      left--;
      u8 q[12];
      unpack48(rkey[w.first], q);
      printf("  example at depth %d: ", d);
      for (int k = 0; k < 12; k++) printf(" %d", q[k]);
      printf("  %d\n", repc[gone[rng() % gone.size()]]);
    }
  };

  // Res_{L+1}.  Res_L is large, so its shards are loaded in groups.  A group answers the membership questions about its own rows; the survivors
  // are the candidates for the next group.  Every row belongs to exactly one shard, so every (state, move) pair is tested exactly once.
  const int G = max<int>(1, (int)ceil(total / 1.6e9));
  vector<const u8*> res(NROWS, nullptr), target(NROWS, nullptr);
  Pool pool;
  vector<u8> times(NROWS, 0);
  set<u32> pick;
  while (pick.size() < 40) pick.insert(rng() % NROWS);
  for (u32 i : pick) watch.push_back({i, {}});
  printf("tail: %.2f GB of unresolved states on disk, tested against %d groups of shards  [%.0fs, %.2f GB]\n", total / 1e9, G, el(),
         footprint() / 1e9);
  for (int g = 0; g < G; g++) {
    int a = g * NR2 / G, b = (g + 1) * NR2 / G;
    vector<Blob> own;
    for (int i = a; i < b; i++) {
      own.push_back(load(i));
      for (const u8* p : own.back().rec) {
        CHECK(!target[recId(p)], "row %u stored twice", recId(p));
        target[recId(p)] = p;
        times[recId(p)]++;
      }
    }
    vector<const u8*> nx(NROWS, nullptr);
    Pool np;
    if (g == 0) {
      atomic<u64> nrec(0), nel(0), nst(0);
      for (int i = 0; i < NR2; i++) {
        bool in = i >= a && i < b;
        Blob x;
        if (!in) x = load(i);
        const Blob& y = in ? own[i - a] : x;
        for (const u8* p : y.rec)
          for (auto& w : watch)
            if (w.first == recId(p)) w.second = columnsOf(p);
        par(y.rec.size(), 64, [&](size_t s, size_t e, int t) {
          for (size_t j = s; j < e; j++) {
            const u8* p = y.rec[j];
            u32 id = recId(p);
            vector<u16> cur = columnsOf(p);
            nrec++;
            nel += cur.size();
            nst += (u64)(64 / stabN[id]) * cur.size();
            survivors(id, target, cur);
            nx[id] = np.put(t, id, cur);
          }
        });
        if (!in) freeBig(x.p, x.n);
      }
      CHECK(nrec == NROWS && nel == elements && ALL_STATES - nst == within[LAST], "shards hold %llu rows, %llu slots, %llu states", (u64)nrec,
            (u64)nel, (u64)nst);
    } else
      par(NROWS, 256, [&](size_t s, size_t e, int t) {
        for (size_t j = s; j < e; j++) {
          vector<u16> cur = columnsOf(res[j]);
          survivors(j, target, cur);
          nx[j] = np.put(t, j, cur);
        }
      });
    for (u32 i = 0; i < NROWS; i++) CHECK(nx[i], "row %u lost", i);
    res.swap(nx);
    pool.clear();
    swap(pool, np);
    fill(target.begin(), target.end(), nullptr);
    for (auto& x : own) freeBig(x.p, x.n);
  }
  for (u8 x : times) CHECK(x == 1, "a row was tested %d times", x);

  int d = LAST + 1;
  u64 deep = ALL_STATES - within[LAST], slots = elements;
  for (;; d++) {  // res = Res_d, the states farther than d
    vector<u64> st(T, 0), sl(T, 0), rw(T, 0);
    par(NROWS, 1 << 14, [&](size_t a, size_t b, int t) {
      for (size_t i = a; i < b; i++) {
        u32 n = recCount(res[i]);
        st[t] += (u64)(64 / stabN[i]) * n;
        sl[t] += n;
        rw[t] += n > 0;
      }
    });
    u64 S = 0, L = 0, R = 0;
    for (int t = 0; t < T; t++) {
      S += st[t];
      L += sl[t];
      R += rw[t];
    }
    report(d, ALL_STATES - S, "tail");
    printf("  still unresolved: %llu states (%llu slots in %llu rows)\n", S, L, R);
    examples(d, res);
    if (!L) break;
    deep = S;
    slots = L;
    watch.clear();
    set<u32> seen;
    for (int k = 0; k < 64; k++) {
      u32 i = rng() % NROWS;
      for (u32 z = 0; z < NROWS && !recCount(res[i]); z++) i = i + 1 == NROWS ? 0 : i + 1;
      if (seen.insert(i).second) watch.push_back({i, columnsOf(res[i])});
    }
    vector<const u8*> nx(NROWS);
    Pool np;
    par(NROWS, 256, [&](size_t a, size_t b, int t) {
      for (size_t i = a; i < b; i++) {
        vector<u16> cur = columnsOf(res[i]);
        survivors(i, res, cur);
        nx[i] = np.put(t, i, cur);
      }
    });
    res.swap(nx);
    pool.clear();
    swap(pool, np);
  }
  u64 cov = 0, sum = 0;
  for (u32 i = 0; i < NROWS; i++) cov += (u64)(64 / stabN[i]) * (NC - recCount(res[i]));
  for (int i = 0; i <= d; i++) sum += within[i] - (i ? within[i - 1] : 0);
  printf("coverage: %llu states reached, %llu expected: %s\n", cov, ALL_STATES, cov == ALL_STATES ? "complete" : "INCOMPLETE");
  CHECK(cov == ALL_STATES && sum == ALL_STATES, "coverage check failed (layers add up to %llu)", sum);
  printf("states at the maximum depth %d: %llu (%llu slots)\n", d, deep, slots);
  return d;
}

int main(int ac, char** av) {
  PLAIN = getenv("MS3_PLAIN") != nullptr;
  LAST = BALL + HOPS;
  string mode = ac > 1 ? av[1] : "";
  CHECK(mode == "" || mode == "check" || mode == "tail", "usage: merged_stage3_btmc [check | tail]");
  setvbuf(stdout, 0, _IOLBF, 0);
  startWatchdog();
  struct rlimit rl;
  getrlimit(RLIMIT_NOFILE, &rl);
  rl.rlim_cur = min<rlim_t>(rl.rlim_max, 2048);
  setrlimit(RLIMIT_NOFILE, &rl);
  const char* e = getenv("MS3_DIR");
  if (!e) {
    const char* t = getenv("TMPDIR");
    workDir = string(t ? t : "/tmp") + "/merged_stage3_btmc";
  } else workDir = e;
  mkdir(workDir.c_str(), 0700);
  if (const char* m = getenv("MS3_SAVE")) SAVE = max(0, (int)ceil(60 * atof(m)));
  setupGeometry();
  setupColumns();
  setupSymV();
  setupMoves();
  {
    mt19937_64 rng(99);
    for (int i = 0; i < 200000; i++) {
      St s = randomState(rng);
      int g;
      u64 k = rowcanonSlow(s.p, g);
      u64 q = canonRow(rowOfPerm(s.p));
      CHECK(q >> 24 == k && (int)(q & 15) == g, "vector canonicalisation");
    }
  }
  enumerateRows();
  checkCodec();
  if (mode == "" && SAVE && !access(okName().c_str(), F_OK)) {
    printf("an earlier run has finished step B in %s\n", workDir.c_str());
    mode = "tail";
  }
  CHECK(mode != "" || SAVE || access(ckName().c_str(), F_OK), "%s is a checkpoint: set MS3_SAVE to continue from it, or delete it", ckName().c_str());
  if (mode != "tail") {
    RowStore S, N;
    hashSearch(8, S);
    rowSearch(8, N);
    CHECK(same(S, N), "row-wise search and hash search disagree");
    N.freeAll();
    printf("row-wise search from the goals: same set at depth 8, byte for byte  (%.0fs)\n", el());
    Axis XU = mkAxis(1), XF = mkAxis(2);
    for (int d = 9; d <= BALL; d++) {
      report(d, pullAll(S, N), "row-wise");
      if (d == 9) checkBlocks(XU, XF, S, 8, sampleRows(40, 40, 1), false);
      S.take(N);
    }
    printf("S_%d occupies %.2f GB\n", BALL, S.bytes / 1e9);
    checkBlocks(XU, XF, S, BALL, sampleRows(200, 0, 2), true);
    checkBlocks(XU, XF, S, BALL, sampleRows(0, 40, 3), false);
    Forecast F = forecast(XU, XF, S, 2000);
    if (mode == "check") {
      printf("all checks passed; peak memory %.2f GB\n", peakMem / 1e9);
      return 0;
    }
    stepB(XU, XF, S, sampleRows(400, 200, 4), F);
    S.freeAll();
  }
  int D = tailSearch();
  printf("RESULT: merged stage 3, BTM %s compounds: maximum depth D = %d.  %.0f s, peak memory %.2f GB, peak disk %.1f GB\n", PLAIN ? "without" : "with", D,
         before + el(), peakMem / 1e9, diskPeak / 1e9);
  if (!getenv("MS3_KEEP")) {
    for (int i = 0; i < NR2; i++) unlink(Buckets::path(resName(), i).c_str());
    unlink(okName().c_str());
    rmdir(workDir.c_str());
  }
}
