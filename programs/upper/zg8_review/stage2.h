// stage2.h -- stage 2 with the 47 moves, by columns.
//
// STATE (S, q): S = the 12 wing places that hold the wings called low, q = column (C, F, p):  C = 8 of the 16 spots off the F/B axis (the spots of pair B's
//   colours), F = 4 of the 8 F/B spots (the spots of pair A's first colour), p = sign of the wing permutation.  12,870 x 70 x 2 = 1,801,800 columns.
// GOALS: S in {LOW, HIGH}, C in {R/L spots, U/D spots}, F one of the 12 patterns, p = 0: 48 states.
// D(S, q) = least number of stage 2 moves to a goal (the 47 moves are closed under inverses).
// Turns and mirror images of the cube that keep the F/B axis permute moves and goals, so they keep D.  So do the complements of S, of C, of F.
//
// REACH.  Ball of radius 5 around the goals by plain search over raw states, no symmetry used, kept by columns.  D(S, q) <= 8 iff some word w of at most 3 moves
//   has D(w S, w q) <= 5.  Words that differ by one of the 16 symmetries at the end give the same sets; one of them is kept.
#pragma once
#include "geom.h"
namespace zr {
static const int NC = 12870, NF = 70, NQ = NC * NF * 2;
static u16 cRank[65536], cBits[NC];
static u8 fRank[256], fBits[NF];
static inline u32 qC(u32 q) { return (u32)cBits[q / (2 * NF)] << 8; }
static inline u32 qF(u32 q) { return fBits[q / 2 % NF]; }
static inline u32 qOf(u32 C, u32 F, int p) { return ((u32)cRank[C >> 8] * NF + fRank[F]) * 2 + p; }
static inline u32 qMap(u32 q, const SetMap& c, int odd) { return qOf(c(qC(q)), c(qF(q)), (q & 1) ^ odd); }
struct Klass {
  u32 rep;
  int size;
};
static vector<Klass> KL;    // columns up to the 16 symmetries and the complements of C and of F
static vector<u16> klassOf;  // of every raw column
static bool goalCol(u32 q) { return !(q & 1) && (qC(q) == XS || qC(q) == YS) && isP12(qF(q)); }

static void buildColumns() {
  int n = 0;
  memset(cRank, 0xff, sizeof cRank), memset(fRank, 0xff, sizeof fRank);
  for (u32 v = 0; v < 65536; v++)
    if (__builtin_popcount(v) == 8) cBits[n] = v, cRank[v] = n++;
  REQ(n == NC, "8 of 16");
  n = 0;
  for (u32 v = 0; v < 256; v++)
    if (__builtin_popcount(v) == 4) fBits[n] = v, fRank[v] = n++;
  REQ(n == NF, "4 of 8");
  klassOf.assign(NQ, 0xffff);
  for (u32 q = 0; q < (u32)NQ; q++) {
    if (klassOf[q] != 0xffff) continue;
    const u16 k = KL.size();
    int sz = 0;
    for (int g : SYZ)
      for (int e = 0; e < 4; e++) {
        const u32 C = SYC[g](qC(q)), F = SYC[g](qF(q)), r = qOf(e & 1 ? C ^ SIDE : C, e & 2 ? F ^ ZS : F, q & 1);
        if (klassOf[r] == 0xffff) klassOf[r] = k, sz++;
        REQ(klassOf[r] == k, "classes overlap");
      }
    KL.push_back({q, sz});
  }
  u64 all = 0;
  for (auto& k : KL) all += k.size;
  REQ(all == (u64)NQ, "classes do not cover the columns");
}

// ball around the goals, by columns
struct Ball {
  int radius = -1;
  vector<u32> off, set;       // sets S of column q: set[off[q] .. off[q+1]), increasing
  vector<u64> layer;          // number of raw states at each distance
  vector<u8> dist;            // distance of every entry
  int find(u32 S, u32 q) const {  // distance, or -1
    auto a = set.begin() + off[q], b = set.begin() + off[q + 1], it = std::lower_bound(a, b, S);
    return it != b && *it == S ? dist[it - set.begin()] : -1;
  }
};
static void buildBall(Ball& B, int R, bool say) {
  vector<vector<u64>> L(1);  // layers as sorted keys q << 24 | S
  for (u32 q = 0; q < (u32)NQ; q++)
    if (goalCol(q)) L[0].push_back((u64)q << 24 | LOWW), L[0].push_back((u64)q << 24 | HIGHW);
  std::sort(L[0].begin(), L[0].end());
  REQ(L[0].size() == 48, "%zu goals", L[0].size());
  for (int d = 0; d < R; d++) {
    const int parts = L[d].size() > 200000 ? 64 : 1;  // the candidates are made in parts, by columns, to keep memory small
    vector<u64> next;
    const u64 qs = (NQ + parts - 1) / parts;
    vector<vector<u64>> out(parts);
    std::mutex mu;
    parFor(parts, 1, [&](size_t pt, int) {
      vector<u64> c;
      if (parts > 1) c.reserve(L[d].size() * MV2.size() / parts * 5 / 4);
      for (int m : MV2) {
        u32 lastq = ~0u, q2 = 0;
        for (u64 s : L[d]) {
          const u32 q = s >> 24;
          if (q != lastq) lastq = q, q2 = qMap(q, MVC[m], MV[m].odd);
          if (q2 / qs == pt) c.push_back((u64)q2 << 24 | MVW[m]((u32)s & FULL));
        }
      }
      std::sort(c.begin(), c.end());
      c.erase(std::unique(c.begin(), c.end()), c.end());
      vector<u64> e;
      for (u64 s : c) {  // a neighbour of layer d lies in layer d-1, d or d+1
        if (std::binary_search(L[d].begin(), L[d].end(), s)) continue;
        if (d && std::binary_search(L[d - 1].begin(), L[d - 1].end(), s)) continue;
        e.push_back(s);
      }
      vector<u64>().swap(c);
      e.shrink_to_fit();
      out[pt].swap(e);
    });
    size_t total = 0;
    for (auto& v : out) total += v.size();
    next.reserve(total);
    for (auto& v : out) next.insert(next.end(), v.begin(), v.end()), vector<u64>().swap(v);
    REQ(std::is_sorted(next.begin(), next.end()), "layer order");
    L.push_back(std::move(next));
    if (say) printf("  stage 2 ball: distance %d, %zu raw states  (%.0f s, %.2f GB)\n", d + 1, L.back().size(), secs(), footprintBytes() / 1e9);
  }
  B.radius = R;
  B.layer.clear();
  size_t tot = 0;
  for (auto& l : L) B.layer.push_back(l.size()), tot += l.size();
  B.off.assign(NQ + 1, 0), B.set.resize(tot), B.dist.resize(tot);
  for (auto& l : L)
    for (u64 s : l) B.off[(s >> 24) + 1]++;
  for (int q = 0; q < NQ; q++) B.off[q + 1] += B.off[q];
  // merge the layers column by column
  vector<size_t> at(L.size(), 0);
  size_t o = 0;
  for (u32 q = 0; q < (u32)NQ; q++) {
    vector<std::pair<u32, u8>> v;
    for (size_t d = 0; d < L.size(); d++)
      while (at[d] < L[d].size() && (L[d][at[d]] >> 24) == q) v.push_back({(u32)L[d][at[d]++] & FULL, (u8)d});
    std::sort(v.begin(), v.end());
    REQ(o == B.off[q], "offsets");
    for (auto& x : v) B.set[o] = x.first, B.dist[o++] = x.second;
  }
  REQ(o == tot, "ball size");
}

// The ball in a file (named by ZR_BALL), so that small programs start fast and stay small.  Written once, read back with a checksum.
static u64 ballSum(const Ball& B) {
  u64 h = 1469598103934665603ull;
  auto mix = [&](const void* p, size_t n) {
    const u8* q = (const u8*)p;
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
      u64 v;
      memcpy(&v, q + i, 8);
      h = (h ^ v) * 0x9e3779b97f4a7c15ull, h ^= h >> 29;
    }
    for (; i < n; i++) h = (h ^ q[i]) * 1099511628211ull;
  };
  mix(B.off.data(), B.off.size() * 4), mix(B.set.data(), B.set.size() * 4), mix(B.dist.data(), B.dist.size()), mix(B.layer.data(), B.layer.size() * 8);
  return h;
}
static void getBall(Ball& B, int R) {
  const char* fn = getenv("ZR_BALL");
  if (fn)
    if (FILE* f = fopen(fn, "rb")) {
      u64 head[4];
      REQ(fread(head, 8, 4, f) == 4 && head[0] == (u64)R, "%s: radius", fn);
      B.radius = R, B.layer.resize(R + 1), B.off.resize(NQ + 1), B.set.resize(head[1]), B.dist.resize(head[1]);
      REQ(fread(B.layer.data(), 8, R + 1, f) == (size_t)R + 1 && fread(B.off.data(), 4, NQ + 1, f) == (size_t)NQ + 1 && fread(B.set.data(), 4, head[1], f) == head[1] &&
              fread(B.dist.data(), 1, head[1], f) == head[1] && fgetc(f) == EOF,
          "%s: length", fn);
      fclose(f);
      REQ(ballSum(B) == head[2], "%s: checksum", fn);
      return;
    }
  buildBall(B, R, false);
  if (fn) {
    const string tmp = string(fn) + ".tmp";
    FILE* f = fopen(tmp.c_str(), "wb");
    const u64 head[4] = {(u64)R, B.set.size(), ballSum(B), 0};
    REQ(f && fwrite(head, 8, 4, f) == 4 && fwrite(B.layer.data(), 8, R + 1, f) == (size_t)R + 1 && fwrite(B.off.data(), 4, NQ + 1, f) == (size_t)NQ + 1 &&
            fwrite(B.set.data(), 4, B.set.size(), f) == B.set.size() && fwrite(B.dist.data(), 1, B.dist.size(), f) == B.dist.size() && !fclose(f) && !rename(tmp.c_str(), fn),
        "writing %s", fn);
  }
}

struct Word {
  P24 c, w;
  int odd, n;
  u8 m[4];  // positions in MV
};
static vector<Word> stage2Words(int L, bool upToSymmetry) {  // products of at most L stage 2 moves; shortest first
  vector<Word> out(1);
  for (int i = 0; i < 24; i++) out[0].c[i] = out[0].w[i] = i;
  out[0].odd = out[0].n = 0;
  typedef std::array<u8, 48> Key;
  auto key = [&](const Word& a) {
    Key best;
    best.fill(255);
    for (int g : SYZ) {
      if (!upToSymmetry && g != SYZ[0]) continue;
      Key k;
      const Sym& y = SYMS[g];
      for (int i = 0; i < 24; i++) k[i] = upToSymmetry ? y.c[a.c[i]] : a.c[i], k[24 + i] = upToSymmetry ? y.w[a.w[i]] : a.w[i];
      best = std::min(best, k);
    }
    return best;
  };
  std::set<Key> seen{key(out[0])};
  size_t a = 0;
  for (int d = 1; d <= L; d++) {
    const size_t b = out.size();
    for (; a < b; a++)
      for (int m : MV2) {
        Word x = out[a];
        x.c = then(x.c, MV[m].c), x.w = then(x.w, MV[m].w), x.odd ^= MV[m].odd, x.m[x.n++] = m;
        if (seen.insert(key(x)).second) out.push_back(x);
      }
  }
  return out;
}

// sets of wing sets as 2^24 bits
static const size_t BITW = 1u << 18;
typedef vector<u64> Bits;
static inline bool has(const Bits& b, u32 s) { return b[s >> 6] >> (s & 63) & 1; }
static inline void put(Bits& b, u32 s) { b[s >> 6] |= 1ull << (s & 63); }
static u64 count(const Bits& b) {
  u64 n = 0;
  for (u64 w : b) n += __builtin_popcountll(w);
  return n;
}
struct Reach {  // all S with D(S, q) <= ball radius + L
  const Ball& B;
  vector<Word> W;
  vector<SetMap> winv;
  Reach(const Ball& b, int L, bool upToSymmetry = true) : B(b), W(stage2Words(L, upToSymmetry)) {
    winv.reserve(W.size());
    for (auto& x : W) winv.push_back(SetMap(inverse(x.w)));
  }
  static u32 img(const P24& p, u32 s) {
    u32 r = 0;
    for (; s; s &= s - 1) r |= 1u << p[__builtin_ctz(s)];
    return r;
  }
  u32 column(u32 q, const Word& x) const { return qOf(img(x.c, qC(q)), img(x.c, qF(q)), (q & 1) ^ x.odd); }  // x applied to a column
  void operator()(u32 q, Bits& R) const {
    std::fill(R.begin(), R.end(), 0);
    for (size_t i = 0; i < W.size(); i++) {
      const u32 r = column(q, W[i]);
      const SetMap& f = winv[i];
      for (u32 j = B.off[r], e = B.off[r + 1]; j < e; j++) put(R, f(B.set[j]));
    }
  }
};

//---------------------------------------------------------------------------------------------- the author's files, translated with up4_map.txt
struct Up4Map {
  P24 c, w, ci, wi;  // my place -> up4 place, and back
  explicit Up4Map(const char* fn) {
    FILE* f = fopen(fn, "r");
    REQ(f, "cannot read %s", fn);
    int v;
    for (int i = 0; i < 24; i++) REQ(fscanf(f, "%d", &v) == 1, "map"), c[i] = v;
    for (int i = 0; i < 24; i++) REQ(fscanf(f, "%d", &v) == 1, "map"), w[i] = v;
    fclose(f);
    ci = inverse(c), wi = inverse(w);
  }
  static u32 img(const P24& p, u32 s) {
    u32 r = 0;
    for (; s; s &= s - 1) r |= 1u << p[__builtin_ctz(s)];
    return r;
  }
  // the author's centre masks: spots 0..15 = L R D U, 16..23 = B F
  u32 col(u32 ud, u32 fb, int p) const { return qOf(img(ci, ud), img(ci, fb), p); }
};
struct AuthorClass {
  int k;       // the author's number
  u32 q;       // my column
  int size;    // columns / 4
  double share;
  char st;     // c covered, b bad, u undecided
};
static vector<AuthorClass> readAuthorClasses(const char* fn, const Up4Map& M) {
  vector<u32> cu, fu;  // the author's class lists: increasing masks that contain the first spot (s2common.h)
  for (u32 v = 1; v < 65536; v += 2)
    if (__builtin_popcount(v) == 8) cu.push_back(v);
  for (u32 v = 1; v < 256; v += 2)
    if (__builtin_popcount(v) == 4) fu.push_back(v << 16);
  REQ(cu.size() == 6435 && fu.size() == 35, "class lists");
  vector<AuthorClass> out;
  FILE* f = fopen(fn, "r");
  REQ(f, "cannot read %s", fn);
  char line[512];
  while (fgets(line, sizeof line, f)) {
    AuthorClass a;
    int c, i, p;
    char s[32];
    REQ(sscanf(line, "CLASS %d %d %d %d %d %lf %31s", &a.k, &c, &i, &p, &a.size, &a.share, s) == 7, "line: %s", line);
    a.q = M.col(cu.at(c), fu.at(i), p), a.st = s[0];
    REQ(!strcmp(s, "covered") || !strcmp(s, "bad") || !strcmp(s, "undecided"), "status %s", s);
    out.push_back(a);
  }
  fclose(f);
  return out;
}
static vector<u8> readGoodBits(const char* fn, const Up4Map& M, u64& entries) {  // per raw column: 1 = in the author's good table
  vector<u8> bits(1u << 22), g(NQ, 0);
  FILE* f = fopen(fn, "rb");
  REQ(f && fread(bits.data(), 1, bits.size(), f) == bits.size() && fgetc(f) == EOF, "%s is not 2^25 bits", fn);
  fclose(f);
  entries = 0;
  for (u32 i = 0; i < 1u << 25; i++)
    if (bits[i >> 3] >> (i & 7) & 1) {
      const u32 v8 = i >> 1 & 255, v16 = i >> 9 & 0xffff;
      REQ(__builtin_popcount(v8) == 4 && __builtin_popcount(v16) == 8, "a set bit is not a column");
      const u32 q = M.col(v16, v8 << 16, i & 1);
      REQ(!g[q], "a column twice");
      g[q] = 1, entries++;
    }
  return g;
}
}  // namespace zr
