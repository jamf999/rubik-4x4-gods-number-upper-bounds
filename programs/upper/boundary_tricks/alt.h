// alt.h -- the other endings that the last move of an optimal stage solution leaves open, found by brute force over the move and
// rotation tables of up4.h.  No other code is shared.
//
// Let a stage end at a goal E = q P: P is the position one move before the end, q the last move of a solution of least cost.  Any
// sequence m of total cost at most cost(q) that takes P to a goal of the stage, followed by any whole-cube rotation r (free: a
// position and its rotations are the same position), is an ending of the same cost.  It ends at g E with g = r m q^-1.  This file
// finds all such g, for every possible last move q, by trying every rotation r and every m of one move, or of two moves when
// cost(q) = 2.  A g is kept only if it takes every goal of the stage to a goal, in the frame (orientation) the next stage uses.
//
// Conventions (as in up4.h): a table d sends the piece at position i to position d[i].  after(b, a) = a first, then b.
#pragma once
#ifndef ALT_NO_UP4  // up4.h has no include guard: define this when it is already included (by merged_stage3.cpp)
#include "../up4.h"
#endif
#include <algorithm>
#include <cstdio>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <vector>

namespace alt {
typedef uint8_t u8;
typedef uint32_t u32;

struct Perm {
  u8 c[24], w[24], x[24];
};
inline bool operator<(const Perm& a, const Perm& b) { return memcmp(&a, &b, sizeof(Perm)) < 0; }
inline bool operator==(const Perm& a, const Perm& b) { return !memcmp(&a, &b, sizeof(Perm)); }
inline Perm ident() {
  Perm p;
  for (int i = 0; i < 24; i++) p.c[i] = p.w[i] = p.x[i] = i;
  return p;
}
inline Perm ofMove(int k) {
  Perm p;
  memcpy(p.c, BMV[k].c, 24);
  memcpy(p.w, BMV[k].w, 24);
  memcpy(p.x, BMV[k].x, 24);
  return p;
}
inline Perm ofSym(int s) {
  Perm p;
  memcpy(p.c, SYM[s].c, 24);
  memcpy(p.w, SYM[s].w, 24);
  memcpy(p.x, SYM[s].x, 24);
  return p;
}
inline Perm after(const Perm& b, const Perm& a) {
  Perm o;
  for (int i = 0; i < 24; i++) {
    o.c[i] = b.c[a.c[i]];
    o.w[i] = b.w[a.w[i]];
    o.x[i] = b.x[a.x[i]];
  }
  return o;
}
inline Perm inverse(const Perm& a) {
  Perm o;
  for (int i = 0; i < 24; i++) {
    o.c[a.c[i]] = i;
    o.w[a.w[i]] = i;
    o.x[a.x[i]] = i;
  }
  return o;
}
inline u32 img(const u8* d, u32 s) {
  u32 o = 0;
  for (int i = 0; i < 24; i++)
    if (s >> i & 1) o |= 1u << d[i];
  return o;
}
template<class T> inline int odd(const T* p, int n) {  // 1 if the permutation is odd
  int s = 0;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++) s ^= p[j] > p[i];
  return s;
}
inline int cost(int met, const BM& m) {  // as in stages.cpp: 0 SSTM, 1 OBTM, 2 BTM
  bool o = m.i == 0 || m.j == 3;
  int w = m.j - m.i + 1;
  return met == 2 ? 1 : met == 1 ? (o ? 1 : 2) : w;
}
inline bool singleOuter(const BM& m) { return m.i == m.j && (m.i == 0 || m.i == 3); }
inline bool inH2(const BM& m) { return m.t == 2 || (singleOuter(m) && m.ax != 2); }
inline bool inS2(const BM& m) { return inH2(m) || (m.ax == 2 && m.i >= 1 && m.j <= 2); }
inline int inverseMove(int k) { return k - BMV[k].t + (4 - BMV[k].t); }  // rows t = 1, 2, 3 are consecutive in up4.h
inline std::string name(int k) {
  const BM& m = BMV[k];
  static const char* t[4] = {"", "+", "2", "-"};
  std::string s(1, "xyz"[m.ax]);
  s += std::to_string(m.i);
  if (m.j > m.i) s += std::to_string(m.j);
  return s + t[m.t];
}

// The sets the goals are made of.  FACE: 0 L 1 R 2 D 3 U 4 B 5 F.
struct Frame {
  u32 LOW = 0, HIGH, UD = 0, RL = 0, FB = 0, face[6] = {0};
  std::vector<u32> pat;  // the 12 F/B patterns: the B face spots and their images under H2, as in stages.cpp
  std::set<u32> patSet;
  int slotOf[24];        // dedge number of a wing position
  std::vector<Perm> goal3;  // the four goals of the merged stage 3: the solved cube turned by the rotations that keep every axis
  Frame() {
    for (int i = 0; i < 24; i++) {
      if (!WCLASS[i]) LOW |= 1u << i;
      face[FACE[i]] |= 1u << i;
    }
    HIGH = 0xffffff ^ LOW;
    RL = face[0] | face[1];
    UD = face[2] | face[3];
    FB = face[4] | face[5];
    pat.push_back(face[4]);
    patSet.insert(face[4]);
    for (size_t k = 0; k < pat.size(); k++)
      for (int m = 0; m < NBM; m++)
        if (inH2(BMV[m])) {
          u32 t = img(BMV[m].x, pat[k]);
          if (patSet.insert(t).second) pat.push_back(t);
        }
    int n = 0;
    for (int i = 0; i < 24; i++)
      if (i < PARTNER[i]) slotOf[i] = slotOf[PARTNER[i]] = n++;
    for (int s = 0; s < 48; s++)
      if (SYM[s].det == 1 && img(SYM[s].x, UD) == UD && img(SYM[s].x, RL) == RL) goal3.push_back(ofSym(s));
  }
  bool patOK(const Perm& g) const {
    for (u32 f : pat)
      if (!patSet.count(img(g.x, f))) return false;
    return true;
  }
  // a reduced cube goes to a reduced cube that is a legal 3x3x3: dedges kept whole, faces to faces, no flip or permutation parity
  bool reduced(const Perm& g) const {
    for (int i = 0; i < 24; i++)
      if (g.w[PARTNER[i]] != PARTNER[g.w[i]]) return false;
    int fp[6];
    for (int f = 0; f < 6; f++) {
      u32 t = img(g.x, face[f]);
      fp[f] = -1;
      for (int h = 0; h < 6; h++)
        if (t == face[h]) fp[f] = h;
      if (fp[f] < 0) return false;
    }
    int e[12], c[8];
    for (int i = 0; i < 24; i++) e[slotOf[i]] = slotOf[g.w[i]];
    for (int i = 0; i < 24; i++) c[CCUB[i]] = CCUB[g.c[i]];
    if (odd(e, 12) ^ odd(c, 8) ^ odd(fp, 6)) return false;
    return !(__builtin_popcount(img(g.w, LOW) & HIGH) & 1);
  }
  // stage 3 state of the position g(solved): wing matching, centres, last parity, as defined in merged_stage3.cpp
  struct S3 {
    int pi[12], cen[6], b;
    bool operator==(const S3& o) const { return !memcmp(this, &o, sizeof(S3)); }
  };
  bool stage3(const Perm& g, S3& s) const {
    int lo[12], hi[12], inL[24], inH[24], k = 0;
    memset(inL, -1, sizeof inL);
    memset(inH, -1, sizeof inH);
    for (int e = 1; e >= 0; e--)
      for (int i = 0; i < 24; i++)
        if (WCLASS[i] == 0 && WE[i] == e) {
          lo[k] = i;
          hi[k] = PARTNER[i];
          inL[i] = inH[PARTNER[i]] = k;
          k++;
        }
    int at[24];  // wing at each position
    for (int i = 0; i < 24; i++) at[g.w[i]] = i;
    int sl[12], cc[8];
    for (int j = 0; j < 12; j++) {
      int w = at[lo[j]];
      int p = g.w[PARTNER[w]];
      if (inH[p] < 0) return false;
      s.pi[j] = inH[p];
      sl[j] = inL[w] >= 0 ? inL[w] : inH[w];
    }
    for (int f = 0; f < 6; f++) s.cen[f] = img(g.x, face[f]);
    for (int i = 0; i < 24; i++) cc[CCUB[g.c[i]]] = CCUB[i];
    s.b = odd(sl, 12) ^ odd(cc, 8);
    return true;
  }
};

enum { B12 = 1, B23 = 2, B34 = 3 };
// Does g take every goal of the stage ending at boundary b to a goal, in the frame of the next stage?
inline bool keeps(const Frame& F, int b, const Perm& g) {
  if (b == B12) return img(g.x, F.FB) == F.FB && F.patOK(g);
  if (b == B23)
    return img(g.w, F.LOW) == F.LOW && img(g.x, F.UD) == F.UD && img(g.x, F.FB) == F.FB && !odd(g.w, 24) && F.patOK(g);
  return F.reduced(g);  // B34: the next stage is a 3x3x3 solve, which takes any legal reduced cube
}
// Is g a symmetry of the goal set of the stage itself (used to find the possible last moves)?  For B34 that is the stricter goal of
// the merged stage 3: every one of its four goals goes to one of them.
inline bool keepsOwn(const Frame& F, int b, const Perm& g) {
  if (b != B34) return keeps(F, b, g);
  if (!keeps(F, B23, g)) return false;
  std::vector<Frame::S3> G;
  for (auto& r : F.goal3) {
    Frame::S3 s;
    if (!F.stage3(r, s)) return false;
    G.push_back(s);
  }
  for (auto& r : F.goal3) {
    Frame::S3 s;
    if (!F.stage3(after(g, r), s)) return false;
    bool in = false;
    for (auto& t : G) in |= t == s;
    if (!in) return false;
  }
  return true;
}
// moves of the stage that ends at boundary b
inline bool stageMove(int met, int b, int k) {
  if (b == B12) return true;
  if (b == B23) return inS2(BMV[k]);
  return inH2(BMV[k]) && cost(met, BMV[k]) == 1;
}
// q can be the last move of a solution of least cost iff no rotation r makes r q^-1 (equivalently r q) a goal symmetry
inline bool possibleLast(const Frame& F, int met, int b, int q) {
  if (!stageMove(met, b, q)) return false;
  for (int s = 0; s < 48; s++)
    if (SYM[s].det == 1 && keepsOwn(F, b, after(ofSym(s), ofMove(inverseMove(q))))) return false;
  return true;
}

struct Alt {
  Perm g;                // ending g E
  std::vector<int> seq;  // a sequence m that realises it from P (then rotation rot)
  int rot, cost;
};
// rotations that the next stage treats as symmetries: g and r g count as the same ending
inline std::vector<Perm> frameRotations(const Frame& F, int b) {
  std::vector<Perm> R;
  for (int s = 0; s < 48; s++)
    if (SYM[s].det == 1 && keeps(F, b, ofSym(s))) R.push_back(ofSym(s));
  return R;
}
inline Perm canonical(const std::vector<Perm>& R, const Perm& g) {
  Perm best = after(R[0], g);
  for (auto& r : R) best = std::min(best, after(r, g));
  return best;
}
inline std::vector<Alt> alternatives(const Frame& F, int met, int b, int q) {
  const int C = cost(met, BMV[q]);
  std::vector<std::vector<int>> seqs;
  for (int k = 0; k < NBM; k++)
    if (cost(met, BMV[k]) <= C) seqs.push_back({k});
  for (int a = 0; a < NBM; a++)
    for (int k = 0; k < NBM; k++)
      if (cost(met, BMV[a]) + cost(met, BMV[k]) <= C) seqs.push_back({a, k});  // a first, then k
  std::vector<Perm> R = frameRotations(F, b);
  Perm qi = ofMove(inverseMove(q));
  std::map<Perm, Alt> found;
  for (auto& sq : seqs) {
    Perm m = ident();
    int c = 0;
    for (int k : sq) {
      m = after(ofMove(k), m);
      c += cost(met, BMV[k]);
    }
    Perm mq = after(m, qi);
    for (int s = 0; s < 48; s++) {
      if (SYM[s].det != 1) continue;
      Perm g = after(ofSym(s), mq);
      if (!keeps(F, b, g)) continue;
      Perm k = canonical(R, g);
      auto it = found.find(k);
      if (it == found.end() || it->second.cost > c || (it->second.cost == c && it->second.seq.size() > sq.size()))
        found[k] = Alt{g, sq, s, c};
    }
  }
  std::vector<Alt> out;
  for (auto& e : found) out.push_back(e.second);
  std::sort(out.begin(), out.end(), [](const Alt& a, const Alt& b) { return a.seq.size() != b.seq.size() ? a.seq.size() < b.seq.size() : a.seq < b.seq; });
  return out;
}
inline std::string seqName(const std::vector<int>& s) {
  std::string r;
  for (int k : s) r += (r.empty() ? "" : " ") + name(k);
  return r;
}
}  // namespace alt
