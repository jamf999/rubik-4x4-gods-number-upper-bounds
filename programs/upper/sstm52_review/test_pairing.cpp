// test_pairing.cpp -- tests of pairing.h: join() against the definition, planted bad pairings, and complete lists on small problems against
// a plain enumeration that uses only signOfLabelling and set membership.
#include "pairing.h"
#include <arm_neon.h>
static std::mt19937_64 rng(20261224);
static Pairing randomPairing() {
  int v[24];
  for (int i = 0; i < 24; i++) v[i] = i;
  std::shuffle(v, v + 24, rng);
  Pairing m;
  for (int k = 0; k < 12; k++) m.x[k] = std::max(v[2 * k], v[2 * k + 1]), m.y[k] = std::min(v[2 * k], v[2 * k + 1]);
  return m;
}
static std::array<int, 24> keyOf(const Pairing& m) { std::array<int, 24> f; for (int k = 0; k < 12; k++) f[m.x[k]] = m.y[k], f[m.y[k]] = m.x[k]; return f; }
int main() {
  guardMemory(1.0);
  buildCube();
  const Bits all = allTwelve();
  // 1. legal sets: 2048 of 4096, closed under complement, sign flips with one swap
  for (int r = 0; r < 50; r++) {
    Pairing m = randomPairing();
    vector<u32> a, b;
    legalSets(m, 0, a), legalSets(m, 1, b);
    NEED(a.size() == 2048 && b.size() == 2048, "legal sets");
    std::set<u32> A(a.begin(), a.end()), B(b.begin(), b.end());
    NEED(A.size() == 2048 && B.size() == 2048, "distinct");
    for (u32 s : a) NEED(A.count(s ^ ALL24) && !B.count(s), "complement");
    for (int k = 0; k < 12; k++) NEED(B.count(a[7] ^ (1u << m.x[k]) ^ (1u << m.y[k])), "one swap");
  }
  printf("legal sets: 2048 per parity, closed under complement, one swap changes the parity (50 random pairings)\n");
  // 2. join against the definition for every size and place
  for (int m = 0; m <= 16; m += 2) for (int i = 0; i <= m; i++) {
    size_t w = m + 1 >= 6 ? 1u << (m + 1 - 6) : 1;
    vector<u64> a(w), b(w), r(m >= 6 ? 1u << (m - 6) : 1);
    for (auto& v : a) v = rng() | rng();
    for (auto& v : b) v = rng() | rng();
    if (m + 1 < 6) a[0] &= (1ull << (1u << (m + 1))) - 1, b[0] &= (1ull << (1u << (m + 1))) - 1;
    u64 n = PairSearch::join(a.data(), b.data(), r.data(), m, i), c = 0;
    for (u32 T = 0; T < 1u << m; T++) {
      u32 lo = T & ((1u << i) - 1), hi = T >> i, u = lo | hi << (i + 1), v = u | 1u << i;
      bool want = (a[u >> 6] >> (u & 63) & 1) && (b[v >> 6] >> (v & 63) & 1);
      NEED(want == (bool)(r[T >> 6] >> (T & 63) & 1), "join m=%d i=%d", m, i);
      c += want;
    }
    NEED(c == n, "join count");
  }
  printf("join agrees with its definition for all sizes and places\n");
  PairSearch ps;
  // 3. U = all sets: every pairing is bad, so the first leaf stops; U = nothing: none
  Bits none(BW, 0);
  NEED(ps.run(all, all, 0) == 1 && ps.run(all, all, 1) == 1 && ps.run(none, all, 0) == 0, "trivial cases");
  // 4. planted: U = legal sets of 1 to 4 pairings + random sets of density d; the search must list every planted pairing
  int plantedTotal = 0;
  for (int r = 0; r < 60; r++) {
    double dens = r % 6 * 0.1;
    int p = rng() & 1, k = 1 + rng() % 4;
    Bits U(BW, 0);
    if (dens > 0) {
      std::uniform_real_distribution<double> d01(0, 1);
      for (u32 m = 0; m < 1u << 23; m++) if (__builtin_popcount(m) == 12 && d01(rng) < dens) put(U, m), put(U, m ^ ALL24);
    }
    std::set<std::array<int, 24>> want, got;
    vector<u32> L;
    for (int j = 0; j < k; j++) {
      Pairing m = randomPairing();
      legalSets(m, p, L);
      for (u32 s : L) put(U, s);
      want.insert(keyOf(m));
    }
    ps.onBad = [&](const Pairing& m) { got.insert(keyOf(m)); return false; };
    double t0 = now();
    int rc = ps.run(U, all, p);
    NEED(rc == 0, "listing run stopped");
    for (auto& q : want) NEED(got.count(q), "a planted pairing was missed (density %.1f)", dens);
    plantedTotal += want.size();
    if (r < 12) printf("  planted %zu, density %.1f: listed %zu, nodes %llu, %.2f s\n", want.size(), dens, got.size(), ps.allNodes(), now() - t0);
    // the other parity must not list them unless they are bad there too (checked from the definition)
    got.clear();
    NEED(ps.run(U, all, !p) == 0, "listing run stopped");
    for (auto& q : want) {
      Pairing m; int c = 0;
      for (int i = 0; i < 24; i++) if (q[i] < i) m.x[c] = i, m.y[c] = q[i], c++;
      legalSets(m, !p, L);
      bool bad = true;
      for (u32 s : L) bad &= has(U, s);
      NEED(bad == (bool)got.count(q), "wrong parity handling");
    }
  }
  printf("planted pairings: all %d found, parity handled correctly\n", plantedTotal);
  // 5. complete lists against plain enumeration: 18 or 16 places are paired by a fixed random partial pairing (all its sets allowed), and the
  //    remaining 6 or 8 places carry a random family, so all bad pairings that contain the fixed part can be listed by brute force; U is
  //    exactly the union of these, everything else is reached, so the search must return exactly the brute-force list.
  long lists = 0, badTotal = 0;
  for (int r = 0; r < 400; r++) {
    int f = r % 2 ? 9 : 8, n = 24 - 2 * f, p = rng() & 1;
    Pairing base = randomPairing();
    vector<int> freeP;
    for (int k = f; k < 12; k++) freeP.push_back(base.x[k]), freeP.push_back(base.y[k]);
    std::sort(freeP.begin(), freeP.end());
    vector<u32> tops;  // allowed (n/2)-subsets of the free places
    std::map<u32, bool> ok;
    double dens = 0.5 + 0.08 * (rng() % 6);
    std::uniform_real_distribution<double> d01(0, 1);
    for (u32 v = 0; v < 1u << n; v++) if (__builtin_popcount(v) == n / 2) { u32 m = 0; for (int i = 0; i < n; i++) if (v >> i & 1) m |= 1u << freeP[i]; ok[m] = d01(rng) < dens; }
    Bits U(BW, 0);
    for (auto& kv : ok) if (kv.second) for (int c = 0; c < 1 << f; c++) { u32 S = kv.first; for (int k = 0; k < f; k++) S |= 1u << (c >> k & 1 ? base.y[k] : base.x[k]); put(U, S); }
    // brute force over all pairings of the free places joined with the fixed part
    std::set<std::array<int, 24>> want, got;
    std::function<void(vector<int>, Pairing, int)> go = [&](vector<int> fr, Pairing m, int k) {
      if (fr.empty()) {
        vector<u32> L;
        legalSets(m, p, L);
        for (u32 s : L) if (!has(U, s)) return;
        want.insert(keyOf(m));
        return;
      }
      for (size_t j = 1; j < fr.size(); j++) { vector<int> g; for (size_t i = 1; i < fr.size(); i++) if (i != j) g.push_back(fr[i]); m.x[k] = fr[j], m.y[k] = fr[0]; go(g, m, k + 1); }
    };
    go(freeP, base, f);
    ps.onBad = [&](const Pairing& m) { got.insert(keyOf(m)); return false; };
    NEED(ps.run(U, all, p) == 0, "listing run stopped");
    for (auto& q : want) NEED(got.count(q), "the search missed a bad pairing");
    // anything extra is confirmed bad by leaf(); it can only be a pairing that does not contain the fixed part
    for (auto& q : got) if (!want.count(q)) { bool inside = true; for (int k = 0; k < f; k++) inside &= q[base.x[k]] == base.y[k]; NEED(!inside, "the search lists a pairing that brute force rejects"); }
    lists++, badTotal += want.size();
  }
  printf("complete lists agree with brute force on %ld small problems (%ld bad pairings)\n", lists, badTotal);
  printf("PAIRING SEARCH TESTS PASS  (%.1f s, peak %.2f GB)\n", now(), peakFoot / 1e9);
}
