# burnside.py -- number of classes of stage 1' states, by Burnside's lemma from coordinates only (no table, no other file).
# State: (a1, a2, b, c) = a partition of the 24 centre spots into sets of 4, 4, 8, 8, and a wing parity.
# Group: 48 symmetries x {exchange a1, a2} x {exchange b, c}; it acts trivially on the parity.
from itertools import permutations, product
from collections import Counter
from math import factorial as f
spots = [p for p in product((-3, -1, 1, 3), repeat=3) if sorted(map(abs, p)) == [1, 1, 3]]
assert len(spots) == 24
# each spot sits on the face of its coordinate +-3
index = {p: i for i, p in enumerate(spots)}
syms = []
for perm in permutations(range(3)):
    for s in product((1, -1), repeat=3):
        syms.append([index[tuple(s[k] * p[perm[k]] for k in range(3))] for p in spots])
assert len({tuple(g) for g in syms}) == 48
def cycles(g):
    seen, out = set(), []
    for i in range(24):
        if i not in seen:
            n, j = 0, i
            while j not in seen:
                seen.add(j); j = g[j]; n += 1
            out.append(n)
    return out
def fixed(g, x, y):
    # colourings h of the spots with h(g s) = sigma(h(s)), sigma = exchange of colours 0,1 if x and of 2,3 if y
    sigma = [1, 0] if x else [0, 1]
    sigma += [3, 2] if y else [2, 3]
    ways = Counter({(0, 0, 0, 0): 1})
    for n in cycles(g):
        new = Counter()
        for c in range(4):
            cnt, k = [0] * 4, c
            for _ in range(n):
                cnt[k] += 1; k = sigma[k]
            if k != c: continue
            for w, m in ways.items():
                t = tuple(w[i] + cnt[i] for i in range(4))
                if t[0] <= 4 and t[1] <= 4 and t[2] <= 8 and t[3] <= 8: new[t] += m
        ways = new
    return ways[(4, 4, 8, 8)]
raw = f(24) // (f(4) * f(4) * f(8) * f(8))
assert fixed(list(range(24)), 0, 0) == raw
total = sum(fixed(g, x, y) for g in syms for x in (0, 1) for y in (0, 1))
assert total % 192 == 0
print("raw states", 2 * raw, " classes", 2 * total // 192)
# the same number of raw coordinates, 331,292,911,950 = 735,471 x 35 x 12,870, also counts (a, a1 up to exchange, b) without the parity;
# its classes are fewer, so a class total of 6,902,491,710 belongs to the index with the parity
blind = sum(fixed(g, x, 0) for g in syms for x in (0, 1))
assert blind % 96 == 0
print("without parity, second and third pair told apart: classes", blind // 96)
