// climb.h -- a local search for pairings with few legal sets in R (used to make hard positions and to attack the claims).
#pragma once
#include "pairs.h"
struct Pairing { u8 x[12], y[12]; };
static int legalIn(const Pairing& m, int p, const SetBits& R) {  // number of legal sets of the pairing in R
  const int base = sgnMS(m.x, m.y) ^ p;           // number of exchanges must have this parity
  int n = 0;
  u32 S = 0, fl[12];
  for (int k = 0; k < 12; k++) S |= 1u << m.x[k], fl[k] = 1u << m.x[k] | 1u << m.y[k];
  for (int g = 0, ex = 0;;) {  // Gray code
    if (ex == base) n += sbHas(R, S);
    if (++g == 4096) break;
    S ^= fl[__builtin_ctz(g)], ex ^= 1;
  }
  return n;
}
static Pairing randomPairing(std::mt19937_64& r) { u8 o[24]; for (int i = 0; i < 24; i++) o[i] = i; std::shuffle(o, o + 24, r); Pairing m; for (int k = 0; k < 12; k++) m.x[k] = o[2 * k], m.y[k] = o[2 * k + 1]; return m; }
static Pairing hardPairing(const SetBits& R, int p, std::mt19937_64& r, int starts, int& least) {
  Pairing best = randomPairing(r);
  least = legalIn(best, p, R);
  for (int s = 0; s < starts; s++) {
    Pairing m = randomPairing(r);
    int n = legalIn(m, p, R);
    for (bool better = true; better && n;) {
      better = false;
      Pairing to = m;
      for (int i = 0; i < 12; i++) for (int j = 0; j < i; j++) for (int e = 0; e < 2; e++) { Pairing t = m; std::swap(e ? t.x[i] : t.y[i], t.y[j]); const int v = legalIn(t, p, R); if (v < n) n = v, to = t, better = true; }
      m = to;
    }
    if (n < least) least = n, best = m;
  }
  return best;
}
