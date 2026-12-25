// s1p.h -- rows, columns and raw look-ups of the reviewer's stage 1' table (see s1p.cpp).
#pragma once
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include "geom.h"
static const u32 NCOLS = 6435;            // b up to exchanging the second and third pair
static const int COLW = 202, ROWW = 404;  // 64-bit words per (row, parity) and per row, 32 slots of 2 bits each
static const u64 M55 = 0x5555555555555555ull;
static const u64 CODE[4] = {0, M55, M55 << 1, ~0ull};
static std::string dataDir() {
  const char* e = getenv("RV_DATA");
  REQUIRE(e, "set RV_DATA to a working folder");
  return e;
}
struct ColMap {
  u16 lo[256], hi[256];
  template <class R> inline u32 operator()(u32 mask, const R& r) const { return r.colIdx[lo[mask & 255] | hi[mask >> 8]]; }
};
struct Rows {
  u32 n = 0;
  std::vector<u32> a, a1;    // representatives: the least (a, a1) of the class; increasing
  std::vector<u8> orbit;     // class size under the 96 maps
  std::vector<u32> nb;       // nb[row * 36 + u] = row2 << 7 | g : map g takes u(representative of row) to the representative of row2
  std::vector<u8> T1;        // stage 1 distance (pair on an axis in its P12), a function of the row
  std::map<u32, std::vector<u8>> stab;  // for rows with orbit < 96
  std::vector<u32> colMask;  // 16-bit masks (places outside a, in increasing order) without the last place
  std::vector<u16> colIdx;   // both halves of a split give the same column
  int inv[48];
  Rows() {
    colIdx.assign(65536, 0xffff);
    for (u32 m = 0; m < 32768; m++) if (__builtin_popcount(m) == 8) { colIdx[m] = colIdx[m ^ 0xffff] = colMask.size(); colMask.push_back(m); }
    REQUIRE(colMask.size() == NCOLS, "columns");
    for (int g = 0; g < 48; g++) for (int h = 0; h < 48; h++) if (sameAction(compose(SYMS[g].a, SYMS[h].a), compose(SYMS[0].a, SYMS[0].a))) inv[g] = h;
    REQUIRE(sameAction(SYMS[0].a, compose(SYMS[0].a, SYMS[0].a)), "SYMS[0] must be the identity");
  }
  static inline void mapA(int g, u32 a, u32 a1, u32& x, u32& x1) { x = SXI[g % 48](a), x1 = SXI[g % 48](a1); if (g >= 48) x1 ^= x; }
  static inline int get(const u64* w, u32 c) { return __atomic_load_n(w + c / 32, __ATOMIC_RELAXED) >> (c % 32 * 2) & 3; }
  static void listValue(const u64* w, int v, std::vector<u16>& L) {
    L.clear();
    for (int i = 0; i < COLW; i++) {
      u64 x = __atomic_load_n(w + i, __ATOMIC_RELAXED) ^ CODE[v];
      for (u64 z = ~(x | x >> 1) & M55; z; z &= z - 1) { u32 c = i * 32 + __builtin_ctzll(z) / 2; if (c < NCOLS) L.push_back(c); }
    }
  }
  void make() {
    SubsetIndex<8> I8;
    std::vector<u8> r4(256, 255), m4;
    for (int m = 0; m < 256; m++) if (__builtin_popcount(m) == 4) r4[m] = m4.size(), m4.push_back(m);
    auto raw = [&](u32 x, u32 x1) { return (size_t)I8(x) * 70 + r4[gather(x1, x)]; };
    std::vector<u32> code(I8.set.size() * 70, ~0u);
    u64 sum = 0;
    for (size_t i = 0; i < code.size(); i++) if (code[i] == ~0u) {
      u32 A = I8.set[i / 70], A1 = scatter(m4[i % 70], A);
      int k = 0;
      std::vector<u8> st;
      for (int g = 0; g < 96; g++) {
        u32 x, x1;
        mapA(g, A, A1, x, x1);
        if (x == A && x1 == A1) st.push_back(g);
        size_t j = raw(x, x1);
        if (code[j] == ~0u) code[j] = n << 7 | (inv[g % 48] + g / 48 * 48), k++;
      }
      REQUIRE(k * st.size() == 96, "orbit-stabiliser");
      if (k < 96) stab[n] = st;
      a.push_back(A), a1.push_back(A1), orbit.push_back(k), n++;
      sum += k;
    }
    REQUIRE(sum == 51482970ull, "rows cover %llu pairs (a, a1)", (unsigned long long)sum);
    nb.resize((size_t)n * 36);
    parFor(n, 1024, [&](size_t r, int) {
      for (int u = 0; u < 36; u++) {
        u32 x = UX[u](a[r]), x1 = UX[u](a1[r]), c = code[raw(x, x1)], y, y1;
        mapA(c & 127, x, x1, y, y1);
        REQUIRE(y == a[c >> 7] && y1 == a1[c >> 7], "neighbour row");
        nb[r * 36 + u] = c;
      }
    });
    T1.assign(n, 255);
    std::vector<u32> cur;
    for (int x = 0; x < 3; x++) for (u32 q : P12[x]) { u32 r = code[raw(AX[x], q)] >> 7; if (T1[r] == 255) T1[r] = 0, cur.push_back(r); }
    printf("rows: %u classes of (a, a1), %zu with a stabiliser  (%.0f s, %.2f GB)\nT1 (OBTM, raw states):", n, stab.size(), secs(), memNow() / 1e9);
    for (int d = 0; !cur.empty(); d++) {
      u64 w = 0;
      std::vector<u32> nx;
      for (u32 r : cur) w += orbit[r];
      printf(" %llu", (unsigned long long)w);
      for (u32 r : cur) for (int u = 0; u < 36; u++) { u32 q = nb[(size_t)r * 36 + u] >> 7; if (T1[q] == 255) T1[q] = d + 1, nx.push_back(q); }
      cur.swap(nx);
    }
    printf("\n");
    for (u8 t : T1) REQUIRE(t != 255, "stage 1 row not reached");
    FILE* f = fopen((dataDir() + "/rows.bin").c_str(), "wb");
    REQUIRE(f, "rows.bin");
    auto put = [&](const void* p, size_t s) { REQUIRE(fwrite(p, 1, s, f) == s, "write rows.bin"); };
    put(&n, 4), put(a.data(), 4ull * n), put(a1.data(), 4ull * n), put(orbit.data(), n), put(T1.data(), n), put(nb.data(), 144ull * n);
    u32 ns = stab.size();
    put(&ns, 4);
    for (auto& s : stab) { u32 h[2] = {s.first, (u32)s.second.size()}; put(h, 8), put(s.second.data(), h[1]); }
    fclose(f);
    printf("wrote rows.bin  (%.0f s, peak %.2f GB)\n", secs(), memPeak / 1e9);
  }
  void load() {
    FILE* f = fopen((dataDir() + "/rows.bin").c_str(), "rb");
    REQUIRE(f, "rows.bin missing: run  s1p rows  first");
    auto get_ = [&](void* p, size_t s) { REQUIRE(fread(p, 1, s, f) == s, "read rows.bin"); };
    get_(&n, 4);
    a.resize(n), a1.resize(n), orbit.resize(n), T1.resize(n), nb.resize((size_t)n * 36);
    get_(a.data(), 4ull * n), get_(a1.data(), 4ull * n), get_(orbit.data(), n), get_(T1.data(), n), get_(nb.data(), 144ull * n);
    u32 ns;
    get_(&ns, 4);
    for (u32 i = 0; i < ns; i++) { u32 h[2]; get_(h, 8); std::vector<u8> s(h[1]); get_(s.data(), h[1]); stab[h[0]] = s; }
    fclose(f);
  }
  // all images of a column under the stabiliser of its row (just c itself for a trivial stabiliser)
  template <class F> inline void forStab(u32 row, u32 c, F f) const {
    if (orbit[row] == 96) { f(c); return; }
    u32 rest = FULL24 ^ a[row], b = scatter(colMask[c], rest);
    for (u8 g : stab.at(row)) f((u32)colIdx[gather(SXI[g % 48](b), rest)]);
  }
  // column map of unit move u from this row; returns the target row
  inline u32 colMap(u32 row, int u, ColMap& M) const {
    u32 e = nb[(size_t)row * 36 + u], r2 = e >> 7, g = (e & 127) % 48;
    const Perm &p = MV[UNIT[u]].a.c, &q = SYMS[g].a.c;
    u32 from = FULL24 ^ a[row], to = FULL24 ^ a[r2];
    u16 bit[16];
    for (int i = 0; from; from &= from - 1, i++) { int s = q[p[__builtin_ctz(from)]]; bit[i] = 1u << __builtin_popcount(to & ((1u << s) - 1)); }
    M.lo[0] = M.hi[0] = 0;
    for (int v = 1; v < 256; v++) { int k = __builtin_ctz(v); M.lo[v] = M.lo[v & (v - 1)] | bit[k]; M.hi[v] = M.hi[v & (v - 1)] | bit[8 + k]; }
    return r2;
  }
  // slot of a raw state, by its least image under the 96 maps (no stored table of raw pairs)
  inline int slotOf(u32 A, u32 A1, u32 b, u32& row, u32& c) const {
    u64 best = ~0ull;
    int bg = 0;
    for (int g = 0; g < 48; g++) {
      u32 x = SXI[g](A), x1 = SXI[g](A1);
      u64 k = (u64)x << 24 | std::min(x1, x ^ x1);
      if (k < best) best = k, bg = g + (x1 <= (x ^ x1) ? 0 : 48);
    }
    u32 x = best >> 24, x1 = best & FULL24;
    u32 lo = 0, hi = n;
    while (lo < hi) { u32 m = (lo + hi) / 2; if (a[m] < x || (a[m] == x && a1[m] < x1)) lo = m + 1; else hi = m; }
    REQUIRE(lo < n && a[lo] == x && a1[lo] == x1, "row not found");
    row = lo;
    c = colIdx[gather(SXI[bg % 48](b), FULL24 ^ x)];
    return bg;
  }
  static bool isTarget(u32 A, u32 A1, u32 b, int p) { int x = axisOfSet(A), y = axisOfSet(b); return p == 0 && x >= 0 && y >= 0 && x != y && inP12(x, A1); }
  // walk from a raw state to a raw target along values v, v-1, ... (mod 3); returns the length.  seed 0: first move, else random choices
  int walk(const u64* TAB, u32 A, u32 A1, u32 b, int p, std::vector<int>* word, u64 seed) const {
    auto val = [&](u32 x, u32 x1, u32 y, int q) { u32 r, c; slotOf(x, x1, y, r, c); return get(TAB + (size_t)r * ROWW + q * COLW, c); };
    int v = val(A, A1, b, p), len = 0;
    REQUIRE(v != 3, "unreached slot");
    std::mt19937_64 rng(seed);
    while (!isTarget(A, A1, b, p)) {
      int cand[36], k = 0;
      for (int u = 0; u < 36; u++) if (val(UX[u](A), UX[u](A1), UX[u](b), p ^ UODD[u]) == (v + 2) % 3) { cand[k++] = u; if (!seed) break; }
      REQUIRE(k && len < 40, "walk stuck after %d moves", len);
      int u = cand[seed ? rng() % k : 0];
      A = UX[u](A), A1 = UX[u](A1), b = UX[u](b), p ^= UODD[u], v = (v + 2) % 3, len++;
      if (word) word->push_back(u);
    }
    REQUIRE(v == 0, "a target with value %d", v);
    return len;
  }
};
struct TableFile {  // the finished table, mapped read-only
  const u64* t;
  size_t bytes;
  explicit TableFile(u32 rows) : bytes((size_t)rows * ROWW * 8) {
    int fd = open((dataDir() + "/s1p.tab").c_str(), O_RDONLY);
    struct stat s;
    REQUIRE(fd >= 0 && !fstat(fd, &s) && (size_t)s.st_size == bytes, "s1p.tab missing or of the wrong size");
    t = (const u64*)mmap(0, bytes, PROT_READ, MAP_SHARED, fd, 0);
    REQUIRE(t != MAP_FAILED, "mmap");
    close(fd);
  }
};
