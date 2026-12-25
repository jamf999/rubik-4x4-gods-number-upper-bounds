// author.cpp -- compares the author's list of all depth-14 states (res13.*) with my own data on sampled groups, slot by slot.
//   author KEYS BITS DIR      KEYS, BITS: input and output of "s3 groups" with 10 + 3 moves;  DIR: folder with res13.000 .. res13.095
// Only the file format and the numbering are taken from the author (read off merged_stage3_btmc.cpp), the code is mine:
//   row = rank of the smallest of the 16 images of P, where the LOW places are numbered with the four upright edges first;
//   column = (class of the D-set * 35 + class of the L-set) * 24 + code of (pattern of B, b); both sets are the ones with the smaller mask;
//   record = 8 bytes (row 24 bits, number of columns 15, k 4, length 21), then the gaps: unary quotient, k low bits, lowest bit first.
#include <atomic>
#include <unordered_map>
#include "s3model.h"
int main(int ac, char** av) {
  guard(2.5, 8);
  NEED(ac == 4, "usage: see the head of the file");
  const Geo G;
  const S3Model M(G, 33);
  // numbering of the LOW places
  std::vector<int> num;
  for (int z = 1; z >= 0; z--)
    for (int i = 0; i < 12; i++)
      if ((abs(G.wing[M.lo[i]][1]) == 1) == z) num.push_back(i);
  u8 pos[12];
  for (int i = 0; i < 12; i++) pos[num[i]] = i;
  auto theirs = [&](const u8* P) {  // P in the author's numbering, as 12 hexadecimal digits
    u8 q[12];
    for (int i = 0; i < 12; i++) q[pos[i]] = pos[P[i]];
    u64 k = 0;
    for (int i = 0; i < 12; i++) k = k << 4 | q[i];
    return k;
  };
  // patterns: 6 pairs, ordered by the smaller mask; the blocks of two pairs that all moves keep together
  std::vector<u32> small;
  for (u32 b : G.P12)
    if (b < (G.FB ^ b)) small.push_back(b);
  NEED(small.size() == 6, "pairs of patterns");
  auto pairOf = [&](u32 b) { return int(std::find(small.begin(), small.end(), std::min(b, G.FB ^ b)) - small.begin()); };
  std::vector<int> order;
  for (int a = 1; a < 6 && order.empty(); a++) {
    std::vector<int> rest;
    for (int i = 1; i < 6; i++)
      if (i != a) rest.push_back(i);
    for (int b = 1; b < 4 && order.empty(); b++) {
      std::vector<int> o{0, a, rest[0], rest[b]};
      for (int i = 1; i < 4; i++)
        if (i != b) o.push_back(rest[i]);
      bool ok = true;
      for (auto& m : M.moves)
        for (int i = 0; i < 6; i += 2) {
          const int x = pairOf(Geo::img(m.x, small[o[i]])), y = pairOf(Geo::img(m.x, small[o[i + 1]]));
          const int px = std::find(o.begin(), o.end(), x) - o.begin(), py = std::find(o.begin(), o.end(), y) - o.begin();
          ok &= px / 2 == py / 2;
        }
      if (ok) order = o;
    }
  }
  NEED(order.size() == 6, "blocks of patterns");
  u32 fOf[24];
  int bOf[24];
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 2; j++)
      for (int z = 0; z < 2; z++) {
        const int c = i / 2 * 8 + z * 4 + i % 2 * 2 + j;
        fOf[c] = j ? G.FB ^ small[order[i]] : small[order[i]];
        bOf[c] = z;
      }
  std::vector<u8> cls;  // 8-bit masks that are smaller than their complement
  for (int i = 0; i < 70; i++)
    if (M.s70[i] < (255 ^ M.s70[i])) cls.push_back(M.s70[i]);
  NEED(cls.size() == 35, "classes");
  // the sampled groups
  std::vector<u64> key;
  FILE* f = fopen(av[1], "rb");
  NEED(f, "cannot read %s", av[1]);
  for (u64 x; fread(&x, 8, 1, f) == 1;) key.push_back(x);
  fclose(f);
  std::vector<u64> bits(key.size() * 77);
  f = fopen(av[2], "rb");
  NEED(f && fread(bits.data(), 8, bits.size(), f) == bits.size() && fgetc(f) == EOF, "cannot read %s", av[2]);
  fclose(f);
  // their row numbers: rank of the smallest image.  All even matchings are run through, and the smallest images are counted
  std::unordered_map<u64, std::vector<int>> want;  // smallest image in their numbering -> samples
  auto images = [&](const u8* P, auto&& each) {
    State s = M.goal();
    memcpy(s.P, P, 12);
    for (auto& g : M.symAct) each(theirs(S3Model::apply(g, s).P));
  };
  for (size_t i = 0; i < key.size(); i++) {
    u8 P[16];
    vst1q_u8(P, S3Model::unpack(key[i] & ~0xFFFFull));
    u64 best = ~0ull;
    images(P, [&](u64 k) { best = std::min(best, k); });
    want[best].push_back(i);
  }
  std::vector<std::vector<u64>> part(132);
  std::vector<std::array<V16, 2>> im;  // the 16 images in their numbering, by table look-ups: P'[j] = t2[P[t1[j]]] (the last 8 from P^-1)
  for (auto& g : M.symAct) {
    u8 t1[16], t2[16];
    for (int i = 0; i < 16; i++) t1[i] = t2[i] = i;
    for (int i = 0; i < 12; i++) {
      const int x = g.swapWing ? g.h[num[i]] : g.a[num[i]], y = g.swapWing ? g.a[num[i]] : g.h[num[i]];
      t1[pos[x]] = i, t2[i] = pos[y];
    }
    im.push_back({vld1q_u8(t1), vld1q_u8(t2)});
  }
  par(132, 1, [&](size_t t, size_t, int) {
    u8 p[16];
    for (int i = 0; i < 16; i++) p[i] = i;
    int x = t / 11, y = t % 11;
    if (y >= x) y++;
    std::vector<int> r{x, y};
    for (int i = 0; i < 12; i++)
      if (i != x && i != y) r.push_back(i);
    do {
      for (int i = 0; i < 12; i++) p[i] = r[i];
      if (r[10] > r[11]) continue;  // each pair of the last two once; the even one of the two orders
      if (oddPerm(p, 12)) std::swap(p[10], p[11]);
      const V16 P = vld1q_u8(p);
      const u64 me = S3Model::pack(P);
      bool least = true;
      V16 Q = P;
      for (int g = 0; g < 16 && least; g++) {
        if (g == 8) {
          u8 q[16];
          for (int i = 0; i < 16; i++) q[p[i]] = i;
          Q = vld1q_u8(q);
        }
        least = S3Model::pack(vqtbl1q_u8(im[g][1], vqtbl1q_u8(g < 8 ? P : Q, im[g][0]))) >= me;
      }
      if (least) part[t].push_back(me >> 16);
    } while (std::next_permutation(r.begin() + 2, r.end()));
    std::sort(part[t].begin(), part[t].end());
  });
  std::unordered_map<u32, const std::vector<int>*> rowOf;
  u64 n = 0, found = 0;
  std::vector<u64> keyOfRow;
  for (auto& v : part)
    for (u64 k : v) {
      const auto it = want.find(k);
      if (it != want.end()) rowOf[n] = &it->second, found++;
      n++;
    }
  NEED(n == 14999140 && found == want.size(), "%llu rows, %llu of %zu found", n, found, want.size());
  printf("%zu sampled groups in %zu rows; row numbers of the author found  [%.0f s]\n", key.size(), want.size(), now());
  std::unordered_map<u32, u64> keyAt;
  n = 0;
  for (auto& v : part)
    for (u64 k : v) {
      if (rowOf.count(n)) keyAt[n] = k;
      n++;
    }
  // the shards
  std::atomic<u64> records{0}, slots{0}, theirsN{0}, mineN{0}, wrong{0}, seen{0};
  par(96, 1, [&](size_t i, size_t, int) {
    char nm[16];
    snprintf(nm, sizeof nm, "/res13.%03zu", i);
    FILE* h = fopen((std::string(av[3]) + nm).c_str(), "rb");
    NEED(h, "cannot read %s", nm);
    fseek(h, 0, SEEK_END);
    std::vector<u8> d(ftell(h) + 8);
    fseek(h, 0, SEEK_SET);
    NEED(fread(d.data(), 1, d.size() - 8, h) == d.size() - 8, "cannot read %s", nm);
    fclose(h);
    for (size_t a = 0; a + 8 < d.size();) {
      u64 head;
      memcpy(&head, &d[a], 8);
      const u32 row = head & 0xFFFFFF, cnt = head >> 24 & 0x7FFF, k = head >> 39 & 15, len = head >> 43;
      records++, slots += cnt;
      const auto it = rowOf.find(row);
      if (it != rowOf.end()) {
        seen++;
        // their matching in my numbering, and the symmetry that makes it one of my rows
        const u64 hex = keyAt.at(row);
        State s = M.goal();
        for (int j = 0; j < 12; j++) s.P[num[j]] = num[hex >> 4 * (11 - j) & 15];
        u64 best = ~0ull;
        int g = 0;
        for (int j = 0; j < 16; j++) {
          const u64 z = S3Model::packP(S3Model::apply(M.symAct[j], s).P);
          if (z < best) best = z, g = j;
        }
        std::vector<u64> set(6 * 77, 0);
        size_t bit = 0;
        const u8* q = &d[a + 8];
        int c = -1;
        for (u32 e = 0; e < cnt; e++) {
          int u = 0, low = 0;
          while (q[bit >> 3] >> (bit & 7) & 1) u++, bit++;
          bit++;
          for (u32 j = 0; j < k; j++, bit++) low |= (q[bit >> 3] >> (bit & 7) & 1) << j;
          c += (u << k) + low + 1;
          NEED(c < 29400, "column");
          State t = s;
          t.u = cls[c / 24 / 35], t.r = cls[c / 24 % 35], t.f = fOf[c % 24] >> 16, t.b = bOf[c % 24];
          const int sl = M.slot(S3Model::apply(M.symAct[g], t));
          u64& w = set[sl / 4900 * 77 + (sl % 4900 >> 6)];
          NEED(!(w >> (sl % 4900 & 63) & 1), "a slot twice");
          w |= 1ull << (sl % 4900 & 63);
        }
        NEED((bit + 7) / 8 == len, "record length");
        for (int j : *it->second) {
          NEED(key[j] >> 16 == best >> 16, "row");
          const u64 *m = &bits[(size_t)j * 77], *o = &set[(key[j] & 7) * 77];
          for (int w = 0; w < 77; w++) {
            const u64 all = w < 76 ? ~0ull : (1ull << (4900 - 76 * 64)) - 1;
            mineN += __builtin_popcountll(~m[w] & all), theirsN += __builtin_popcountll(o[w]);
            wrong += __builtin_popcountll((~m[w] & all) ^ o[w]);
          }
        }
      }
      a += 8 + len;
    }
  });
  NEED(seen == rowOf.size(), "rows without a record");
  printf("the author's files: %llu records, %llu slots\n", (u64)records, (u64)slots);
  printf("in the sample: %llu slots at depth 14 by the author, %llu not within 13 by my data (%.4f%% of all; the author's total is %.4f%%)\n", (u64)theirsN, (u64)mineN,
         100.0 * mineN / (4900.0 * key.size()), 100.0 * slots / (29400.0 * 14999140));
  printf("RESULT author: %llu slots differ among %llu  [%.0f s, peak %.2f GB]\n", (u64)wrong, 4900ull * key.size(), now(), memPeak / 1e9);
  return wrong != 0;
}
