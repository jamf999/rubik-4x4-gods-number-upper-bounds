"""The classes of stage 1 in SSTM, in the numbering of the search programs and in that of the review of the bound 51.

Used by extra_certificates.py and two_routes.py.  The programs number the centre places as in programs/upper/up4.h and the
classes by one integer (decode() in programs/upper/paper_combo/pilot/cert_t.cpp).  The review gives a class by the places of
the pair P, of its first colour and of a second pair, as bit masks in the numbering of programs/upper/sstm51_review/geo.h, and
the wing sign.  Both numberings are read off here from the coordinates of the places."""
import os, re
from itertools import combinations, permutations, product
HERE = os.path.dirname(os.path.abspath(__file__))
UPPER = os.path.join(HERE, "..", "programs", "upper")

# ---- up4.h: the single-layer turns (axis, layer, quarter turns) -> (number of the move, images of the centre places)
rows = re.findall(r"\{(\d),(\d),(\d),(\d),\{[\d,]+\},\{[\d,]+\},\{([\d,]+)\}\}", open(os.path.join(UPPER, "up4.h")).read())
assert len(rows) == 63
single = {(int(a), int(i), int(t)): (k, list(map(int, x.split(",")))) for k, (a, i, j, t, x) in enumerate(rows) if i == j}
assert all(k == 21 * a + 6 * l + t - 1 for (a, l, t), (k, x) in single.items()) and len(single) == 36
def layer(a, i):
    """the layer of the centre place i along the axis a: the one whose quarter turn moves it"""
    l, = (l for l in range(4) if single[a, l, 1][1][i] != i); return l
XYZ = [tuple(layer(a, i) for a in range(3)) for i in range(24)]
assert len(set(XYZ)) == 24

# ---- geo.h: places by direction d = 2 * axis + side, then by the coordinates along the axes a + 1 and a + 2
SPOTS = []
for d in range(6):
    a, side = d // 2, 3 * (d % 2)
    for u, v in product((1, 2), repeat=2):
        c = [0] * 3; c[a], c[(a + 1) % 3], c[(a + 2) % 3] = side, u, v; SPOTS.append(tuple(c))
TO_UP = [XYZ.index(c) for c in SPOTS]
def rot(a, t, c):
    """right-handed: the axis a + 1 goes to a + 2, and a + 2 to minus a + 1"""
    c, b, d = list(c), (a + 1) % 3, (a + 2) % 3
    for _ in range(t): c[b], c[d] = 3 - c[d], c[b]
    return tuple(c)
TURN = {}                                                    # a turn of geo.h, "212" = axis 2, layer 1, two quarter turns -> move of up4.h
for (a, l, t) in single:
    image = {TO_UP[i]: XYZ.index(rot(a, t, c)) if c[a] == l else TO_UP[i] for i, c in enumerate(SPOTS)}
    TURN["%d%d%d" % (a, l, t)], = (k for (b, m, _), (k, x) in single.items() if (b, m) == (a, l) and all(x[i] == j for i, j in image.items()))

# ---- the 48 symmetries: images of the centre places, and what they do to the turns
SYM = []
for pm, sg in product(permutations(range(3)), product((0, 1), repeat=3)):
    g = [XYZ.index(tuple(3 - c[pm[i]] if sg[i] else c[pm[i]] for i in range(3))) for c in XYZ]; conj = {}
    for k, x in single.values():
        y = [0] * 24
        for i in range(24): y[g[i]] = g[x[i]]
        conj[k], = (m for m, z in single.values() if z == y)
    SYM.append((g, conj))
def img(g, m): return sum(1 << g[i] for i in range(24) if m >> i & 1)

# ---- the numbers of the classes: row of P's places, then P's first colour and the second pair, each with its least place
ALL = (1 << 24) - 1
seen, REPS = set(), []
for m in sorted(sum(1 << i for i in c) for c in combinations(range(24), 8)):
    if m not in seen: REPS.append(m); seen.update(img(g, m) for g, _ in SYM)
assert len(REPS) == 15582
ROW = {m: k for k, m in enumerate(REPS)}
S3 = [v for v in range(1 << 7) if bin(v).count("1") == 3]; S7 = [v for v in range(1 << 15) if bin(v).count("1") == 7]
I3, I7 = {v: k for k, v in enumerate(S3)}, {v: k for k, v in enumerate(S7)}
def squeeze(m, s): return sum(1 << k for k, i in enumerate(i for i in range(24) if s >> i & 1) if m >> i & 1)
def spread(v, s): return sum(1 << i for k, i in enumerate(i for i in range(24) if s >> i & 1) if v >> k & 1)
STAB = {}
def decode(n):
    row, r = divmod(n, 450450); a = REPS[row]; key = r >> 1
    return a, spread(1 | S3[key // 6435] << 1, a), spread(1 | S7[key % 6435] << 1, ALL ^ a), r & 1
def numbers(a, a1, b, p):
    """all numbers of a class, each with the symmetry that leads to it"""
    if a not in STAB: STAB[a] = [(g, c) for g, c in SYM if img(g, a) in ROW]
    for g, conj in STAB[a]:
        A = img(g, a); rest = ALL ^ A; A1, B = img(g, a1), img(g, b)
        if not A1 & A & -A: A1 ^= A                          # exchange the two colours of P
        if not B & rest & -rest: B ^= rest                   # exchange the other two pairs
        yield ROW[A] * 450450 + 2 * (I3[squeeze(A1, A) >> 1] * 6435 + I7[squeeze(B, rest) >> 1]) + p, conj
def least(*c): return min(n for n, _ in numbers(*c))
def from_review(a, a1, b, p): return (*(sum(1 << TO_UP[i] for i in range(24) if m >> i & 1) for m in (a, a1, b)), p)
