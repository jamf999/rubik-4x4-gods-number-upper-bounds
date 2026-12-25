// cube3.h -- follow-up to the review: a 3x3x3 solver (two phases, Kociemba's method), written for this check.
//   Places from coordinates -1, 0, 1.  A state lists the piece and its orientation for every place.  Orientation 0 = the piece's own reference sticker lies on the reference
//   sticker of the place: the U/D sticker for corners and U/D edges, the F/B sticker for the four edges between.
//   Phase 1 brings orientations to 0 and the four middle edges to the middle; phase 2 uses U, D and the half turns of the other faces.
//   Six variants (three axes, the state and its inverse) are tried side by side until a solution has at most `enough` turns.  Every solution is applied to the state again.
#pragma once
#include "geom.h"
namespace zr {
struct Cube3 {
  struct St {
    u8 cp[8], co[8], ep[12], eo[12];
    bool operator==(const St& o) const { return !memcmp(this, &o, sizeof(St)); }
  };
  struct Turn {
    int ax, side, t;  // side -1 or 1, t quarter turns right-handed about the positive axis
    u8 ct[8], cw[8], et[12], ef[12];
    bool g1;          // allowed in phase 2
  };
  vector<V3> cor, edg;
  vector<std::array<V3, 3>> cn;  // normals of a corner place: reference sticker first, then clockwise
  vector<std::array<V3, 2>> en;
  Turn tn[18];
  St solved;
  vector<int> G1;
  vector<std::array<u16, 18>> mTw, mFl, mSl, mCp, mUd;
  vector<std::array<u8, 18>> mSp;
  vector<u8> pTS, pFS, pTF, pCS, pUS;
  int slRank[4096];
  vector<int> slMask;
  int sl0;

  static V3 unit(int ax, int s) {
    V3 v{};
    v[ax] = s;
    return v;
  }
  int corner(const V3& p) const { return std::find(cor.begin(), cor.end(), p) - cor.begin(); }
  int edge(const V3& p) const { return std::find(edg.begin(), edg.end(), p) - edg.begin(); }
  St apply(const St& a, int m) const {
    St r;
    const Turn& t = tn[m];
    for (int i = 0; i < 8; i++) r.cp[t.ct[i]] = a.cp[i], r.co[t.ct[i]] = (a.co[i] + t.cw[i]) % 3;
    for (int i = 0; i < 12; i++) r.ep[t.et[i]] = a.ep[i], r.eo[t.et[i]] = a.eo[i] ^ t.ef[i];
    return r;
  }
  static int permRank(const u8* p, int n) {
    int r = 0;
    for (int i = 0; i < n; i++) {
      int c = 0;
      for (int j = i + 1; j < n; j++) c += p[j] < p[i];
      r = r * (n - i) + c;
    }
    return r;
  }
  static void permUnrank(int r, u8* p, int n) {
    int c[12];
    for (int i = n - 1; i >= 0; i--) c[i] = r % (n - i), r /= n - i;
    vector<int> l;
    for (int i = 0; i < n; i++) l.push_back(i);
    for (int i = 0; i < n; i++) p[i] = l[c[i]], l.erase(l.begin() + c[i]);
  }
  static int twist(const St& s) {
    int r = 0;
    for (int i = 0; i < 7; i++) r = r * 3 + s.co[i];
    return r;
  }
  static int flip(const St& s) {
    int r = 0;
    for (int i = 0; i < 11; i++) r = r * 2 + s.eo[i];
    return r;
  }
  int slice(const St& s) const {  // edges 0..7 = U/D edges, 8..11 = middle edges
    int m = 0;
    for (int i = 0; i < 12; i++)
      if (s.ep[i] >= 8) m |= 1 << i;
    return slRank[m];
  }
  Cube3() {
    for (int x : {-1, 1})
      for (int y : {-1, 1})
        for (int z : {-1, 1}) {
          cor.push_back({x, y, z});
          const V3 X = unit(0, x), Y = unit(1, y), Z = unit(2, z);
          if (x * y * z > 0) cn.push_back({Y, X, Z});  // U, R, F is clockwise seen from outside
          else cn.push_back({Y, Z, X});
        }
    for (int mid = 0; mid < 2; mid++)
      for (int x = -1; x <= 1; x++)
        for (int y = -1; y <= 1; y++)
          for (int z = -1; z <= 1; z++)
            if (abs(x) + abs(y) + abs(z) == 2 && (y == 0) == (mid == 1)) {
              edg.push_back({x, y, z});
              const V3 X = unit(0, x), Y = unit(1, y), Z = unit(2, z);
              if (y) en.push_back({Y, x ? X : Z});
              else en.push_back({Z, X});
            }
    REQ(cor.size() == 8 && edg.size() == 12, "places of the 3x3x3");
    int n = 0;
    for (int ax = 0; ax < 3; ax++)
      for (int side : {-1, 1})
        for (int t = 1; t < 4; t++) {
          Turn& m = tn[n++];
          m.ax = ax, m.side = side, m.t = t, m.g1 = ax == 1 || t == 2;
          for (int i = 0; i < 8; i++) {
            const bool on = cor[i][ax] == side;
            const V3 p = on ? quarter(cor[i], ax, t) : cor[i], q = on ? quarter(cn[i][0], ax, t) : cn[i][0];
            m.ct[i] = corner(p), m.cw[i] = std::find(cn[m.ct[i]].begin(), cn[m.ct[i]].end(), q) - cn[m.ct[i]].begin();
            for (int k = 0; k < 3; k++) REQ(cn[m.ct[i]][(m.cw[i] + k) % 3] == (on ? quarter(cn[i][k], ax, t) : cn[i][k]), "clockwise order");
          }
          for (int i = 0; i < 12; i++) {
            const bool on = edg[i][ax] == side;
            const V3 p = on ? quarter(edg[i], ax, t) : edg[i], q = on ? quarter(en[i][0], ax, t) : en[i][0];
            m.et[i] = edge(p), m.ef[i] = en[m.et[i]][0] == q ? 0 : 1;
          }
          if (m.g1) {
            G1.push_back(n - 1);
            for (int i = 0; i < 8; i++) REQ(!m.cw[i], "a phase 2 turn twists a corner");
            for (int i = 0; i < 12; i++) REQ(!m.ef[i] && (m.et[i] < 8) == (i < 8), "a phase 2 turn flips or mixes edges");
          }
        }
    for (int i = 0; i < 8; i++) solved.cp[i] = i, solved.co[i] = 0;
    for (int i = 0; i < 12; i++) solved.ep[i] = i, solved.eo[i] = 0;
    // coordinates and their move tables
    for (int m = 0; m < 4096; m++) {
      slRank[m] = -1;
      if (__builtin_popcount(m) == 4) slRank[m] = slMask.size(), slMask.push_back(m);
    }
    sl0 = slice(solved);
    mTw.resize(2187), mFl.resize(2048), mSl.resize(495), mCp.resize(40320), mUd.resize(40320), mSp.resize(24);
    for (int c = 0; c < 2187; c++) {
      St s = solved;
      int r = c, sum = 0;
      for (int i = 6; i >= 0; i--) s.co[i] = r % 3, sum += r % 3, r /= 3;
      s.co[7] = (3 - sum % 3) % 3;
      for (int m = 0; m < 18; m++) mTw[c][m] = twist(apply(s, m));
    }
    for (int c = 0; c < 2048; c++) {
      St s = solved;
      int r = c, sum = 0;
      for (int i = 10; i >= 0; i--) s.eo[i] = r & 1, sum ^= r & 1, r >>= 1;
      s.eo[11] = sum;
      for (int m = 0; m < 18; m++) mFl[c][m] = flip(apply(s, m));
    }
    for (int c = 0; c < 495; c++) {
      St s = solved;
      int a = 0, b = 8;
      for (int i = 0; i < 12; i++) s.ep[i] = slMask[c] >> i & 1 ? b++ : a++;
      for (int m = 0; m < 18; m++) mSl[c][m] = slice(apply(s, m));
    }
    for (int c = 0; c < 40320; c++) {
      St s = solved;
      permUnrank(c, s.cp, 8), permUnrank(c, s.ep, 8);
      for (int m : G1) {
        const St q = apply(s, m);
        mCp[c][m] = permRank(q.cp, 8), mUd[c][m] = permRank(q.ep, 8);
      }
    }
    for (int c = 0; c < 24; c++) {
      St s = solved;
      permUnrank(c, s.ep + 8, 4);
      for (int i = 8; i < 12; i++) s.ep[i] += 8;
      for (int m : G1) {
        const St q = apply(s, m);
        u8 e[4];
        for (int i = 0; i < 4; i++) e[i] = q.ep[8 + i] - 8;
        mSp[c][m] = permRank(e, 4);
      }
    }
    auto bfs = [&](size_t N, int start, const vector<int>& mv, auto next) {
      vector<u8> d(N, 255);
      vector<u32> q{(u32)start};
      d[start] = 0;
      for (size_t k = 0; k < q.size(); k++)
        for (int m : mv) {
          const u32 y = next(q[k], m);
          if (d[y] == 255) d[y] = d[q[k]] + 1, q.push_back(y);
        }
      REQ(q.size() == N, "a pruning table is not filled: %zu of %zu", q.size(), N);
      return d;
    };
    vector<int> all;
    for (int m = 0; m < 18; m++) all.push_back(m);
    pTS = bfs(2187 * 495, sl0, all, [&](u32 x, int m) { return mTw[x / 495][m] * 495 + mSl[x % 495][m]; });
    pFS = bfs(2048 * 495, sl0, all, [&](u32 x, int m) { return mFl[x / 495][m] * 495 + mSl[x % 495][m]; });
    pTF = bfs(2187 * 2048, 0, all, [&](u32 x, int m) { return mTw[x / 2048][m] * 2048 + mFl[x % 2048][m]; });
    pCS = bfs(40320 * 24, 0, G1, [&](u32 x, int m) { return mCp[x / 24][m] * 24 + mSp[x % 24][m]; });
    pUS = bfs(40320 * 24, 0, G1, [&](u32 x, int m) { return mUd[x / 24][m] * 24 + mSp[x % 24][m]; });
  }
  // '' if the state can be solved by turns of the outer layers, else the reason
  static string illegal(const St& s) {
    int t = 0, f = 0;
    u32 c = 0, e = 0;
    for (int i = 0; i < 8; i++) t += s.co[i], c |= 1u << s.cp[i];
    for (int i = 0; i < 12; i++) f += s.eo[i], e |= 1u << s.ep[i];
    if (c != 0xff || e != 0xfff) return "a piece is missing";
    if (t % 3) return "corner twist";
    if (f % 2) return "edge flip";
    if (permParity(s.cp, 8) != permParity(s.ep, 12)) return "parity";
    return "";
  }
  // conjugation by the turn x -> y -> z -> x of the whole cube (k times), and the inverse, on stickers
  typedef std::map<std::pair<V3, V3>, std::pair<V3, V3>> Stickers;  // home sticker -> place
  static V3 cyc(const V3& v, int k) {
    V3 r = v;
    for (int i = 0; i < k; i++) r = {r[2], r[0], r[1]};
    return r;
  }
  Stickers toStickers(const St& s) const {
    Stickers w;
    for (int i = 0; i < 8; i++)
      for (int k = 0; k < 3; k++) w[{cor[s.cp[i]], cn[s.cp[i]][k]}] = {cor[i], cn[i][(s.co[i] + k) % 3]};
    for (int i = 0; i < 12; i++)
      for (int k = 0; k < 2; k++) w[{edg[s.ep[i]], en[s.ep[i]][k]}] = {edg[i], en[i][s.eo[i] ^ k]};
    return w;
  }
  St fromStickers(const Stickers& w) const {
    St s;
    for (int c = 0; c < 8; c++) {
      const auto& p = w.at({cor[c], cn[c][0]});
      const int i = corner(p.first);
      s.cp[i] = c, s.co[i] = std::find(cn[i].begin(), cn[i].end(), p.second) - cn[i].begin();
    }
    for (int e = 0; e < 12; e++) {
      const auto& p = w.at({edg[e], en[e][0]});
      const int i = edge(p.first);
      s.ep[i] = e, s.eo[i] = en[i][0] == p.second ? 0 : 1;
    }
    return s;
  }
  struct Solver {
    const Cube3& K;
    int enough;
    u64 nodes = 0;
    vector<int> best;  // turns that solve the variant in hand, translated back
    bool have = false;
    St cur;
    int k = 0, path[32];
    bool inv = false;
    explicit Solver(const Cube3& c, int e) : K(c), enough(e) {}
    bool order(int m, int depth) const {  // no face twice in a row; opposite faces in one order
      if (!depth) return true;
      const Turn &a = K.tn[path[depth - 1]], &b = K.tn[m];
      return a.ax != b.ax || a.side < b.side;
    }
    bool phase2(int cp, int ud, int sp, int left, int depth) {
      nodes++;
      if (!left) return cp == 0 && ud == 0 && sp == 0;
      for (int m : K.G1) {
        if (!order(m, depth)) continue;
        const int c = K.mCp[cp][m], u = K.mUd[ud][m], s = K.mSp[sp][m];
        if (K.pCS[c * 24 + s] >= left || K.pUS[u * 24 + s] >= left) continue;
        path[depth] = m;
        if (phase2(c, u, s, left - 1, depth + 1)) return true;
      }
      return false;
    }
    void record(int n) {  // path[0..n) solves the variant: back to the state itself
      vector<int> r;
      for (int i = 0; i < n; i++) {
        const Turn& t = K.tn[path[i]];
        const V3 v = cyc(unit(t.ax, t.side), (3 - k) % 3);
        int ax = 0;
        while (!v[ax]) ax++;
        for (int m = 0; m < 18; m++)
          if (K.tn[m].ax == ax && K.tn[m].side == v[ax] && K.tn[m].t == (inv ? 4 - t.t : t.t)) r.push_back(m);
      }
      REQ((int)r.size() == n, "translation of the turns");
      if (inv) std::reverse(r.begin(), r.end());
      if (!have || r.size() < best.size()) best = r, have = true;
    }
    bool phase1(int tw, int fl, int sl, int left, int depth) {  // true = stop everything
      nodes++;
      if (!left) {
        if (tw || fl || sl != K.sl0) return false;
        if (depth && K.tn[path[depth - 1]].g1) return false;  // the same solution was seen with a shorter phase 1
        St s = cur;
        for (int i = 0; i < depth; i++) s = K.apply(s, path[i]);
        u8 e[4];
        for (int i = 0; i < 4; i++) e[i] = s.ep[8 + i] - 8;
        const int cp = permRank(s.cp, 8), ud = permRank(s.ep, 8), sp = permRank(e, 4);
        const int most = std::min(10, (have ? (int)best.size() - 1 : 30) - depth);
        for (int l = std::max(K.pCS[cp * 24 + sp], K.pUS[ud * 24 + sp]); l <= most; l++)
          if (phase2(cp, ud, sp, l, depth)) {
            record(depth + l);
            break;
          }
        return have && (int)best.size() <= enough;
      }
      for (int m = 0; m < 18; m++) {
        if (!order(m, depth)) continue;
        const int t = K.mTw[tw][m], f = K.mFl[fl][m], s = K.mSl[sl][m];
        if (K.pTS[t * 495 + s] >= left || K.pFS[f * 495 + s] >= left || K.pTF[t * 2048 + f] >= left) continue;
        path[depth] = m;
        if (phase1(t, f, s, left - 1, depth + 1)) return true;
      }
      return false;
    }
    // turns (numbers in tn) that solve s
    vector<int> solve(const St& s, u64 most) {
      have = false, best.clear(), nodes = 0;
      if (s == K.solved) return {};
      St var[6];
      const Stickers w = K.toStickers(s);
      for (int v = 0; v < 6; v++) {
        Stickers x;
        for (auto& e : w) {
          auto a = std::make_pair(cyc(e.first.first, v % 3), cyc(e.first.second, v % 3)), b = std::make_pair(cyc(e.second.first, v % 3), cyc(e.second.second, v % 3));
          if (v < 3) x[a] = b;
          else x[b] = a;
        }
        var[v] = K.fromStickers(x);
      }
      for (int d = 0; d <= 20 && !(have && ((int)best.size() <= enough || nodes > most || d >= (int)best.size())); d++)
        for (int v = 0; v < 6; v++) {
          k = v % 3, inv = v >= 3, cur = var[v];
          const int tw = twist(cur), fl = flip(cur), sl = K.slice(cur);
          if (std::max({K.pTS[tw * 495 + sl], K.pFS[fl * 495 + sl], K.pTF[tw * 2048 + fl]}) > d) continue;
          if (phase1(tw, fl, sl, d, 0)) break;
        }
      REQ(have, "no solution of the 3x3x3");
      St t = s;
      for (int m : best) t = K.apply(t, m);
      REQ(t == K.solved, "the turns found do not solve the 3x3x3");
      return best;
    }
  };
};
}  // namespace zr
