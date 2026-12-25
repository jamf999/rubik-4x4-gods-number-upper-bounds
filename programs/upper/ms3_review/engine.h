// engine.h -- threads, memory guard, staged writes into row bitmaps, dense operations on rows, coded lists.
#pragma once
#include <mach/mach.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <functional>
#include <mutex>
#include <thread>
#include "index.h"
using std::vector;

static double nowS() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static double footGB() {
  task_vm_info_data_t i;
  mach_msg_type_number_t c = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&i, &c) != KERN_SUCCESS) return 0;
  return i.phys_footprint / 1e9;
}
static double MEMCAP = 6.8, PEAK = 0;
static void startMemGuard() {  // aborts the program before it can hurt the machine; everything finished is already on disk
  std::thread([] {
    for (;;) {
      double g = footGB();
      if (g > PEAK) PEAK = g;
      if (g > MEMCAP) {
        printf("ABORT: memory %.2f GB above the cap %.2f GB\n", g, MEMCAP);
        fflush(stdout);
        _exit(3);
      }
      usleep(200000);
    }
  }).detach();
}
static double diskFreeGB(const char* p) {
  struct statvfs s;
  if (statvfs(p, &s)) return 0;
  return (double)s.f_bavail * s.f_frsize / 1e9;
}

// ---------------------------------------------------------------- thread pool
struct Pool {
  int n = 0, left = 0;
  u64 gen = 0;
  vector<std::thread> th;
  std::mutex m;
  std::condition_variable cv, dn;
  std::function<void(int)> f;
  void start(int k) {
    n = k;
    for (int t = 0; t < n; t++) {
      th.emplace_back([this, t] {
        u64 seen = 0;
        for (;;) {
          std::function<void(int)> g;
          {
            std::unique_lock<std::mutex> l(m);
            cv.wait(l, [&] { return gen != seen; });
            seen = gen;
            g = f;
          }
          g(t);
          {
            std::lock_guard<std::mutex> l(m);
            if (--left == 0) dn.notify_one();
          }
        }
      });
      th.back().detach();
    }
  }
  void run(std::function<void(int)> g) {
    std::unique_lock<std::mutex> l(m);
    f = g;
    left = n;
    gen++;
    cv.notify_all();
    dn.wait(l, [&] { return left == 0; });
  }
  void each(size_t cnt, size_t grain, std::function<void(int, size_t)> g) {  // g(thread, i) for i < cnt
    std::atomic<size_t> nx(0);
    run([&](int t) {
      for (size_t a; (a = nx.fetch_add(grain)) < cnt;)
        for (size_t i = a; i < std::min(cnt, a + grain); i++) g(t, i);
    });
  }
};
static Pool POOL;

static u64* newRow() {
  void* p = mmap(nullptr, (ROWB + 65535) / 16384 * 16384, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
  CHECK(p != MAP_FAILED, "mmap row");
  return (u64*)p;
}
static vector<u64*> ROWS;  // pool of row bitmaps
static u64* rowBuf(size_t i) {
  while (ROWS.size() <= i) ROWS.push_back(newRow());
  return ROWS[i];
}

// ---------------------------------------------------------------- staged writes
static const int CHB = 21, NCH = (int)((NPI + (1u << CHB) - 1) >> CHB), LN = 32, BUFN = 65536;
static const int MAXROWS = 160;
static std::atomic<u8> LOCKS[MAXROWS][128];
struct alignas(128) Stage {
  u32 line[NCH][LN];
  u32 ln[NCH], bn[NCH];
  u32* buf;
  u64* bm;
  std::atomic<u8>* lk;
  void init() {
    memset(ln, 0, sizeof ln);
    memset(bn, 0, sizeof bn);
    buf = (u32*)mmap(nullptr, (size_t)NCH * BUFN * 4, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    CHECK(buf != MAP_FAILED, "mmap stage");
    bm = nullptr;
    lk = nullptr;
  }
  void flush(int c) {
    u32 n = bn[c];
    if (!n) return;
    const u32* b = buf + (size_t)c * BUFN;
    u64* w = bm + ((size_t)c << (CHB - 6));
    while (lk[c].exchange(1, std::memory_order_acquire))
      while (lk[c].load(std::memory_order_relaxed)) __builtin_arm_yield();
    for (u32 i = 0; i < n; i++) w[(b[i] & ((1u << CHB) - 1)) >> 6] |= 1ull << (b[i] & 63);
    lk[c].store(0, std::memory_order_release);
    bn[c] = 0;
  }
  void spill(int c) {
    u32* d = buf + (size_t)c * BUFN + bn[c];
    for (int i = 0; i < LN; i += 4) vst1q_u32(d + i, vld1q_u32(line[c] + i));
    if ((bn[c] += LN) == BUFN) flush(c);
  }
  inline void put(u32 a) {
    u32 c = a >> CHB, n = ln[c];
    line[c][n] = a;
    if (__builtin_expect(n == LN - 1, 0)) {
      ln[c] = 0;
      spill(c);
    } else
      ln[c] = n + 1;
  }
  void finish() {
    if (!bm) return;
    for (int c = 0; c < NCH; c++) {
      if (ln[c]) {  // buffers hold a multiple of LN entries and are flushed when full, so there is room
        memcpy(buf + (size_t)c * BUFN + bn[c], line[c], ln[c] * 4);
        bn[c] += ln[c];
        ln[c] = 0;
      }
      flush(c);
    }
    bm = nullptr;
  }
  void target(u64* b, int lockRow) {
    finish();
    bm = b;
    lk = LOCKS[lockRow];
  }
};
struct Th {
  Stage* st;
  Ker K;
  u8* tabs;  // 17 kernel tables
  u64* key;  // NIN + 1024
  u16* in;   // NIN + 64
  Ker ks[17];
};
static vector<Th> TH;
static void initThreads(int n) {
  POOL.start(n);
  TH.resize(n);
  for (auto& h : TH) {
    h.st = (Stage*)aligned_alloc(16384, (sizeof(Stage) + 16383) / 16384 * 16384);
    h.st->init();
    h.tabs = (u8*)mmap(nullptr, TABB * 17, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    CHECK(h.tabs != MAP_FAILED, "mmap tables");
    h.K.tab = h.tabs;
    for (int i = 0; i < 17; i++) h.ks[i].tab = h.tabs + TABB * i;
    h.key = (u64*)aligned_alloc(16384, 16384 * 8);
    h.in = (u16*)aligned_alloc(16384, 16384 * 2);
  }
}
static inline void emit(Stage& s, const u64* key, int n) {
  for (int i = 0; i < n; i++) s.put(addrOfKey(key[i]));
}

// ---------------------------------------------------------------- whole-row helpers
static void zeroRows(const vector<u64*>& r) {
  POOL.each(r.size() * 64, 1, [&](int, size_t i) {
    size_t a = ROWW * (i % 64) / 64, b = ROWW * (i % 64 + 1) / 64;
    memset(r[i / 64] + a, 0, (b - a) * 8);
  });
}
static void copyRow(u64* d, const u64* s) {
  POOL.each(64, 1, [&](int, size_t i) {
    size_t a = ROWW * i / 64, b = ROWW * (i + 1) / 64;
    memcpy(d + a, s + a, (b - a) * 8);
  });
}
static u64 popW(const u64* w, size_t n) {
  u64 r = 0;
  size_t i = 0;
  for (; i + 2 <= n;) {
    uint8x16_t acc = vdupq_n_u8(0);
    size_t e = std::min(n & ~(size_t)1, i + 60);
    for (; i < e; i += 2) acc = vaddq_u8(acc, vcntq_u8(vreinterpretq_u8_u64(vld1q_u64(w + i))));
    r += vaddlvq_u8(acc);
  }
  for (; i < n; i++) r += __builtin_popcountll(w[i]);
  return r;
}
static vector<u64> popRows(const vector<u64*>& r) {
  vector<std::atomic<u64>> c(r.size());
  for (auto& x : c) x = 0;
  POOL.each(r.size() * 16, 1, [&](int, size_t i) {
    size_t a = ROWW * (i % 16) / 16, b = ROWW * (i % 16 + 1) / 16;
    c[i / 16] += popW(r[i / 16] + a, b - a);
  });
  return vector<u64>(c.begin(), c.end());
}
// marks in dst (system to) the images under t of the set bits (flip = 0) or clear bits (flip = ~0) of src (system from)
static void pushDense(u64* dst, int to, const u64* src, int from, const Tr& t, u64 flip) {
  std::atomic<int> nx(0);
  POOL.run([&](int id) {
    Th& h = TH[id];
    buildKer(h.K, t, from, to);
    h.st->target(dst, 0);
    for (int a; (a = nx.fetch_add(32)) < NP;)
      for (int P = a; P < std::min(NP, a + 32); P++) {
        int n = listBlock(src + (size_t)P * WPP, h.in, flip);
        keysOf(h.K, P, h.in, n, h.key);
        emit(*h.st, h.key, n);
      }
    h.st->finish();
  });
}
// dst = t(src), exactly.  cnt = number of set bits of src
static void imageRow(u64* dst, int to, const u64* src, int from, const Tr& t, u64 cnt) {
  zeroRows({dst});
  bool co = cnt > NPI / 2;
  pushDense(dst, to, src, from, t, co ? ~0ull : 0);
  if (co) POOL.each(64, 1, [&](int, size_t i) {
    for (size_t j = ROWW * i / 64; j < ROWW * (i + 1) / 64; j++) dst[j] = ~dst[j];
  });
}

// ---------------------------------------------------------------- structured operations: transforms that keep every quad of the system
static u16* T12;             // [beta][alpha][rho][4096]: moves the 12 bits of one (s0, s1) group
static u16 PS1[NP], PS2[NP];  // sets 1 and 2 of every P block
static void buildQuad() {
  const Index& X = *IX;
  T12 = (u16*)aligned_alloc(16384, 24ull * 24 * 2 * 4096 * 2);
  for (int be = 0; be < 24; be++)
    for (int al = 0; al < 24; al++)
      for (int rho = 0; rho < 2; rho++) {
        u16* t = T12 + ((size_t)(be * 24 + al) * 2 + rho) * 4096;
        u16 bit[12] = {0};
        for (int d = 0; d < 12; d++) {  // target order 2d or 2d+1, whichever has parity rho
          int q = 2 * d + (X.par4[2 * d] != rho);
          bit[X.mul4[X.mul4[al][q]][be] >> 1] |= 1 << d;
        }
        t[0] = 0;
        for (int x = 1; x < 4096; x++) t[x] = t[x & (x - 1)] | bit[__builtin_ctz(x)];
      }
  for (int a = 0; a < 495; a++)
    for (int b = 0; b < 495; b++)
      if (!(X.setMask[a] & X.setMask[b])) {
        int P = a * 70 + X.REL[a * 512 + b];
        PS1[P] = b;
        PS2[P] = X.setRank[4095 ^ X.setMask[a] ^ X.setMask[b]];
      }
}
static bool structured(const Tr& t, int sys) {
  if (t.inv) return false;
  for (int i = 0; i < 12; i++)
    if (IX->iord[sys][t.B[IX->ord[sys][i]]] / 4 != i / 4) return false;
  return true;
}
struct QOp {  // pull operation: target |= T(src)
  const u64* src;
  u16 set[495];
  u8 al[495];
  u8 p0[24][24], off1[24][24], sh1[24][24];
  const u16* tb;
};
static void makeOp(QOp& o, const u64* src, const Tr& T, int sys) {
  const Index& X = *IX;
  CHECK(structured(T, sys), "transform does not keep the quads");
  Tr I = invertT(T);  // source pi = A' . target pi . B'
  o.src = src;
  int be[3];
  for (int j = 0; j < 3; j++) {
    int key = 0;
    for (int i = 0; i < 4; i++) {
      int p = X.iord[sys][I.B[X.ord[sys][4 * j + i]]];
      CHECK(p / 4 == j, "quad");
      key |= (p % 4) << (2 * i);
    }
    be[j] = X.rank4[key];
  }
  for (int s = 0; s < 495; s++) {
    int v[4], c = 0, m = 0, key = 0;
    for (int i = 0; i < 12; i++)
      if (X.setMask[s] >> i & 1) v[c++] = I.A[i];
    for (int i = 0; i < 4; i++) m |= 1 << v[i];
    for (int i = 0; i < 4; i++) key |= __builtin_popcount(m & ((1 << v[i]) - 1)) << (2 * i);
    o.set[s] = X.setRank[m];
    o.al[s] = X.rank4[key];
  }
  for (int a = 0; a < 24; a++)
    for (int q = 0; q < 24; q++) {
      o.p0[a][q] = X.mul4[X.mul4[a][q]][be[0]];
      int g = X.mul4[X.mul4[a][q]][be[1]];
      o.off1[a][q] = 3 * g >> 1;
      o.sh1[a][q] = (g & 1) * 4;
    }
  o.tb = T12 + (size_t)be[2] * 24 * 2 * 4096;
}
static inline void pullBlock(const QOp& o, int P, u16* acc) {
  const Index& X = *IX;
  int i0 = P / 70, i1 = PS1[P], i2 = PS2[P], j0 = o.set[i0], j1 = o.set[i1];
  int Q = j0 * 70 + X.REL[j0 * 512 + j1];
  const u8* s = (const u8*)(o.src + (size_t)Q * WPP);
  const u16* tb = o.tb + (size_t)o.al[i2] * 2 * 4096;
  const u8 *p0 = o.p0[o.al[i0]], *of = o.off1[o.al[i1]], *sh = o.sh1[o.al[i1]];
  for (int a = 0; a < 24; a++) {
    const u8* sa = s + p0[a] * 36;
    const u16* t0 = tb + ((X.parP[P] ^ X.par4[a]) ? 4096 : 0);
    const u16* t1 = tb + ((X.parP[P] ^ X.par4[a]) ? 0 : 4096);
    u16* ac = acc + a * 24;
    for (int b = 0; b < 24; b++) {
      u16 w;
      memcpy(&w, sa + of[b], 2);
      u32 x = (w >> sh[b]) & 0xfff;
      ac[b] |= (X.par4[b] ? t1 : t0)[x];
    }
  }
}
struct DJob {
  u64* dst;  // dst |= union of the operations
  vector<QOp> ops;
};
static void runDense(vector<DJob>& J) {
  POOL.each(J.size() * 128, 1, [&](int, size_t i) {
    DJob& j = J[i / 128];
    for (int P = (int)((long long)NP * (i % 128) / 128); P < (int)((long long)NP * (i % 128 + 1) / 128); P++) {
      alignas(16) u16 acc[576] = {0};
      for (auto& o : j.ops) pullBlock(o, P, acc);
      u64* d = j.dst + (size_t)P * WPP;
      for (int g = 0; g < 576; g += 16, d += 3) {
        const u16* a = acc + g;
        u64 w0 = (u64)a[0] | (u64)a[1] << 12 | (u64)a[2] << 24 | (u64)a[3] << 36 | (u64)a[4] << 48 | (u64)a[5] << 60;
        u64 w1 = (u64)a[5] >> 4 | (u64)a[6] << 8 | (u64)a[7] << 20 | (u64)a[8] << 32 | (u64)a[9] << 44 | (u64)a[10] << 56;
        u64 w2 = (u64)a[10] >> 8 | (u64)a[11] << 4 | (u64)a[12] << 16 | (u64)a[13] << 28 | (u64)a[14] << 40 | (u64)a[15] << 52;
        d[0] |= w0;
        d[1] |= w1;
        d[2] |= w2;
      }
    }
  });
}

// ---------------------------------------------------------------- coded lists of addresses (Rice code of the gaps, 64 independent segments per row)
static const int NSEG = 64;
static inline u32 segP(int s) { return (u32)((u64)NP * s / NSEG); }
struct RSeg {
  u32 n = 0;
  u8 r = 0;
  vector<u8> d;
};
static void encodeSeg(RSeg& o, const u32* a, u32 n, int seg) {
  u32 lo = segP(seg) * NIN, span = (segP(seg + 1) - segP(seg)) * NIN;
  o.n = n;
  double mean = (double)span / (n + 1.0) - 1;
  int r = 0;
  while (r < 27 && (2ull << r) <= mean * 0.6931 + 1e-9) r++;
  o.r = r;
  u64 bits = 0, prev = lo;
  for (u32 i = 0; i < n; i++) {
    bits += ((a[i] - prev) >> r) + 1 + r;
    prev = (u64)a[i] + 1;
  }
  o.d.assign(bits / 8 + 17, 0);
  o.d.shrink_to_fit();
  u8* p = o.d.data();
  u64 acc = 0;
  int nb = 0;
  auto put = [&](u64 v, int k) {  // k <= 48
    acc |= v << nb;
    nb += k;
    memcpy(p, &acc, 8);
    p += nb >> 3;
    acc = (nb >> 3) == 8 ? 0 : acc >> (nb & ~7);
    nb &= 7;
  };
  prev = lo;
  for (u32 i = 0; i < n; i++) {
    u32 g = a[i] - (u32)prev, q = g >> r;
    while (q >= 40) {
      put(0, 40);
      q -= 40;
    }
    put(1ull << q, q + 1);
    if (r) put(g & ((1u << r) - 1), r);
    prev = (u64)a[i] + 1;
  }
  CHECK((size_t)(p - o.d.data()) + 8 <= o.d.size(), "Rice buffer");
  o.d.resize(bits / 8 + 9);  // 8 bytes of padding for the reader
}
static void decodeSeg(const u8* d, u32 n, int r, int seg, u32* out) {
  u64 pos = 0, prev = (u64)segP(seg) * NIN;
  for (u32 i = 0; i < n; i++) {
    u32 q = 0;
    u64 w;
    for (;;) {
      memcpy(&w, d + (pos >> 3), 8);
      w >>= pos & 7;
      if (w & ((1ull << 56) - 1)) break;
      q += 56;
      pos += 56;
    }
    int z = __builtin_ctzll(w);
    q += z;
    pos += z + 1;
    if (r) {
      memcpy(&w, d + (pos >> 3), 8);
      w >>= pos & 7;
      pos += r;
      q = q << r | (u32)(w & ((1u << r) - 1));
    }
    prev += q;
    out[i] = prev++;
  }
}
struct RList {
  RSeg s[NSEG];
  u64 count() const {
    u64 c = 0;
    for (auto& x : s) c += x.n;
    return c;
  }
  u64 bytes() const {
    u64 c = 0;
    for (auto& x : s) c += x.d.size();
    return c;
  }
};
static u64 hashBytes(const u8* p, size_t n, u64 h) {
  while (n >= 8) {
    u64 w;
    memcpy(&w, p, 8);
    h = (h ^ w) * 0x9E3779B97F4A7C15ull;
    h ^= h >> 29;
    p += 8;
    n -= 8;
  }
  while (n--) h = (h ^ *p++) * 0x100000001b3ull;
  return h;
}
struct FHead {
  u64 magic, tag, sum;
  u32 n[NSEG], len[NSEG];
  u8 r[NSEG];
};
static u64 writeList(const std::string& path, const RList& L, u64 tag) {
  FHead h;
  memset(&h, 0, sizeof h);
  h.magic = 0x334c5253334d53ull;
  h.tag = tag;
  h.sum = 1;
  for (int i = 0; i < NSEG; i++) {
    h.n[i] = L.s[i].n;
    h.len[i] = L.s[i].d.size();
    h.r[i] = L.s[i].r;
    h.sum = hashBytes(L.s[i].d.data(), L.s[i].d.size(), h.sum + L.s[i].n);
  }
  std::string t = path + ".tmp";
  FILE* f = fopen(t.c_str(), "wb");
  CHECK(f, "cannot write %s", t.c_str());
  u64 b = sizeof h;
  CHECK(fwrite(&h, sizeof h, 1, f) == 1, "write %s", t.c_str());
  for (int i = 0; i < NSEG; i++) {
    b += h.len[i];
    CHECK(fwrite(L.s[i].d.data(), 1, h.len[i], f) == h.len[i], "write %s", t.c_str());
  }
  CHECK(!fclose(f), "close %s", t.c_str());
  CHECK(!rename(t.c_str(), path.c_str()), "rename %s", path.c_str());
  return b;
}
static void readList(const std::string& path, RList& L, u64 tag) {
  FILE* f = fopen(path.c_str(), "rb");
  CHECK(f, "cannot read %s", path.c_str());
  FHead h;
  CHECK(fread(&h, sizeof h, 1, f) == 1 && h.magic == 0x334c5253334d53ull && h.tag == tag, "bad header in %s", path.c_str());
  u64 sum = 1;
  for (int i = 0; i < NSEG; i++) {
    L.s[i].n = h.n[i];
    L.s[i].r = h.r[i];
    L.s[i].d.resize(h.len[i]);
    CHECK(fread(L.s[i].d.data(), 1, h.len[i], f) == h.len[i], "short file %s", path.c_str());
    sum = hashBytes(L.s[i].d.data(), h.len[i], sum + h.n[i]);
  }
  fclose(f);
  CHECK(sum == h.sum, "checksum of %s", path.c_str());
}
