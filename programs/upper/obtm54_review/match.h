// match.h -- complete enumeration of "bad matchings", written independently of ../paper_combo/families.cpp.
//
// R = set of 12-subsets of the 24 wing places that do NOT reach the stage 3 entry set in time.  A perfect matching M of the places (the
// 12 edges) is bad for wing parity p if every legal labelling S of M lies in R.  S (one place of every pair) is legal iff the wing
// permutation "home-low places -> S, their home partners -> partners" has parity p.
//
// Build M pair by pair: x = lowest unpaired place, y = any other, r = number of unpaired places between x and y.  With f = number of pairs
// whose y lies in S:   parity(M, S) = KAPPA + sum r + f  (mod 2)   (moving y next to x takes r transpositions, exchanging x and y one).
// After some pairs, let A_e (e = 0, 1) be the family of all sets T of half of the unpaired places such that EVERY choice on the finished
// pairs with (sum r + f) = e mod 2 gives choice u T in R.  Adding a pair:
//     T' in A'_e   iff   T' + x in A_(e-r)  and  T' + y in A_(e-r-1).
// With no place left, M is bad iff the empty set is in A_(p - KAPPA).  A_0 and A_1 are byte arrays (bit e) indexed by the subsets, so a
// node costs two table reads per subset.  The only pruning: with n >= 1 pairs to go, any completion has 2^(n-1) labellings of either
// type, so |A_0| and |A_1| must both be at least 2^(n-1).  Nothing else is cut, no symmetry, no ordering heuristics.
#pragma once
#include "geom.h"
struct MatchTables {
  std::vector<u32> sets[13];               // n-subsets of 2n places, increasing
  std::vector<std::vector<u32>> X[13], Y[13];  // X[n][r][t] = index of {0} u emb(T'), Y with {r+1}
  std::vector<std::vector<u16>> XI[13];        // n <= SPARSE: inverse of X[n][r]: index of a set containing 0 -> t (0xffff if it contains r+1)
  static const int SPARSE = 7;                 // levels with at most this many pairs to go use lists of the non-zero entries
  explicit MatchTables(int top) {
    for (int n = 0; n <= top; n++) for (u32 m = 0; m < 1u << (2 * n); m++) if (__builtin_popcount(m) == n) sets[n].push_back(m);
    for (int n = 1; n <= top; n++) {
      std::vector<u32> rk(1u << (2 * n), ~0u);
      for (u32 i = 0; i < sets[n].size(); i++) rk[sets[n][i]] = i;
      X[n].resize(2 * n - 1), Y[n].resize(2 * n - 1), XI[n].resize(n <= SPARSE ? 2 * n - 1 : 0);
      for (int r = 0; r < 2 * n - 1; r++) {
        size_t N = sets[n - 1].size();
        X[n][r].resize(N), Y[n][r].resize(N);
        for (size_t t = 0; t < N; t++) {
          u32 s = sets[n - 1][t], e = (s & ((1u << r) - 1)) << 1 | (s >> r) << (r + 2);
          X[n][r][t] = rk[e | 1u], Y[n][r][t] = rk[e | 1u << (r + 1)];
        }
        if (n <= SPARSE) { XI[n][r].assign(sets[n].size(), 0xffff); for (size_t t = 0; t < N; t++) XI[n][r][X[n][r][t]] = t; }
      }
    }
  }
};
static inline u8 swap01(u8 v) { return (v & 1) << 1 | v >> 1; }
struct MatchSearch {
  const MatchTables& T;
  int top, want;             // want = p - KAPPA mod 2
  u64 limit;                 // stop after this many bad matchings
  bool dense = false;        // true: no lists anywhere (reference version)
  std::atomic<u64> found{0};
  std::atomic<u64> nodes[13];
  std::mutex mu;
  std::vector<std::vector<std::pair<int, int>>> example;  // up to 5 bad matchings (pairs of places)
  MatchSearch(const MatchTables& t, int top_, int want_, u64 lim) : T(t), top(top_), want(want_), limit(lim) { for (auto& n : nodes) n = 0; }
  // child array of A (level n) for rank r; returns false if pruned
  bool child(int n, int r, const u8* A, u8* C) const {
    const u32 *x = T.X[n][r].data(), *y = T.Y[n][r].data();
    size_t N = T.sets[n - 1].size();
    u32 c0 = 0, c1 = 0;
    if (r & 1) for (size_t t = 0; t < N; t++) { u8 v = swap01(A[x[t]]) & A[y[t]]; C[t] = v; c0 += v & 1; c1 += v >> 1; }
    else for (size_t t = 0; t < N; t++) { u8 v = A[x[t]] & swap01(A[y[t]]); C[t] = v; c0 += v & 1; c1 += v >> 1; }
    if (n == 1) return C[0] >> want & 1;
    u32 need = 1u << (n - 2);  // n-1 pairs to go
    return c0 >= need && c1 >= need;
  }
  struct Work { std::vector<u8> buf[13]; std::vector<u16> list[13]; int r[13]; u64 cnt[13]; int top = 0; };
  // the same child computed from the list of non-zero entries of A that contain place 0; C is cleared first
  bool childSparse(int n, int r, const u8* A, const std::vector<u16>& L, std::vector<u8>& C, std::vector<u16>& LC) const {
    const u16* xi = T.XI[n][r].data();
    const u32* y = T.Y[n][r].data();
    u32 c0 = 0, c1 = 0;
    memset(C.data(), 0, C.size());
    LC.clear();
    for (u16 s : L) {
      u16 t = xi[s];
      if (t == 0xffff) continue;
      u8 a = A[s], b = A[y[t]], v = r & 1 ? swap01(a) & b : a & swap01(b);
      if (v) { C[t] = v; c0 += v & 1; c1 += v >> 1; if (n == 1 || (T.sets[n - 1][t] & 1)) LC.push_back(t); }
    }
    if (n == 1) return C[0] >> want & 1;
    u32 need = 1u << (n - 2);
    return c0 >= need && c1 >= need;
  }
  void makeList(int n, Work& w) const { auto& L = w.list[n]; L.clear(); const auto& A = w.buf[n]; for (size_t t = 0; t < A.size(); t++) if (A[t] && (T.sets[n][t] & 1)) L.push_back(t); }
  void report(const Work& w) {
    if (found.fetch_add(1) >= 5) return;
    std::vector<int> left(2 * top);
    std::iota(left.begin(), left.end(), 0);
    std::vector<std::pair<int, int>> M;
    for (int n = top; n >= 1; n--) { int x = left[0], y = left[w.r[n] + 1]; M.push_back({x, y}); left.erase(left.begin() + w.r[n] + 1); left.erase(left.begin()); }
    std::lock_guard<std::mutex> g(mu);
    example.push_back(M);
  }
  void rec(int n, Work& w) {  // w.buf[n] holds the arrays at level n (n pairs to go); for n < SPARSE also w.list[n]
    w.cnt[n]++;
    if (n == 0) { report(w); return; }
    if (n <= MatchTables::SPARSE && !dense) {
      if (n == MatchTables::SPARSE || w.top == n) makeList(n, w);
      for (int r = 0; r < 2 * n - 1 && found < limit; r++) {
        w.r[n] = r;
        if (childSparse(n, r, w.buf[n].data(), w.list[n], w.buf[n - 1], w.list[n - 1])) rec(n - 1, w);
      }
      return;
    }
    for (int r = 0; r < 2 * n - 1 && found < limit; r++) {
      w.r[n] = r;
      if (child(n, r, w.buf[n].data(), w.buf[n - 1].data())) rec(n - 1, w);
    }
  }
  // R as bytes 0/1 over the top-level subsets.  Tasks = first two pairs.  Complete unless `limit` was reached.
  void run(const std::vector<u8>& R) {
    size_t N = T.sets[top].size();
    std::vector<u8> A(N);
    for (size_t i = 0; i < N; i++) A[i] = (R[i] ? 1 : 0) | 2;  // A_0 = R, A_1 = everything
    int k1 = 2 * top - 1, k2 = top >= 2 ? 2 * top - 3 : 1;
    std::vector<std::vector<u8>> first(k1);
    std::vector<char> ok(k1, 0);
    parFor(k1, 1, [&](size_t r, int) { first[r].resize(T.sets[top - 1].size()); ok[r] = child(top, r, A.data(), first[r].data()); });
    nodes[top] = 1;
    if (top == 1) fail("top >= 2 expected");
    parFor((size_t)k1 * k2, 1, [&](size_t z, int) {
      int r1 = z / k2, r2 = z % k2;
      if (r2 == 0 && ok[r1]) nodes[top - 1]++;
      if (!ok[r1] || found >= limit) return;
      Work w;
      for (int n = 0; n <= top; n++) w.cnt[n] = 0, w.r[n] = 0;
      for (int n = 0; n < top - 1; n++) w.buf[n].resize(T.sets[n].size());
      w.r[top] = r1, w.r[top - 1] = r2, w.top = top - 2;
      if (child(top - 1, r2, first[r1].data(), w.buf[top - 2].data())) rec(top - 2, w);
      for (int n = 0; n < top - 1; n++) nodes[n] += w.cnt[n];
    });
  }
};
// parity of the wing permutation  home-low place l_i -> s_i, partner(l_i) -> t_i  straight from the definition
static int labelParity(const std::vector<std::pair<int, int>>& M, u32 S) {
  u8 p[24];
  int k = 0;
  for (int l = 0; l < 24; l++) if (LOWW >> l & 1) {
    int x = M[k].first, y = M[k].second;
    if (!(S >> x & 1)) std::swap(x, y);
    p[l] = x, p[PARTN[l]] = y, k++;
  }
  return oddPerm(p, 24);
}
static int kappa() {  // parity(M, S) for the matching 0-1, 2-3, ... (all r = 0) and S = lower places (f = 0)
  std::vector<std::pair<int, int>> M;
  u32 S = 0;
  for (int i = 0; i < 12; i++) M.push_back({2 * i, 2 * i + 1}), S |= 1u << (2 * i);
  return labelParity(M, S);
}
// direct count of the legal labellings of M (parity p) inside a set given by a predicate
template <class F> static int legalInside(const std::vector<std::pair<int, int>>& M, int p, F in, int* legal = nullptr) {
  int n = 0, tot = 0;
  for (u32 k = 0; k < 4096; k++) {
    u32 S = 0;
    for (int i = 0; i < 12; i++) S |= 1u << (k >> i & 1 ? M[i].second : M[i].first);
    if (labelParity(M, S) != p) continue;
    tot++;
    n += in(S);
  }
  if (legal) *legal = tot;
  return n;
}
