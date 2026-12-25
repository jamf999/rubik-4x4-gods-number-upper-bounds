#!/usr/bin/env python3
"""cube.py -- a 4x4x4 as 96 coloured stickers, written from scratch (nothing is imported from the solver programs).

A sticker is (position, outward normal), positions in {-3,-1,1,3}^3.  A cube is a list of 96 colours; a colour is the normal of its home face.
A turn or a whole-cube rotation is a permutation d of the 96 sticker places: what is at place i goes to place d[i].
Axis 0 = x (L to R), 1 = y (D to U), 2 = z (B to F); layer k of an axis is the coordinate -3+2k, as in up4.h.
"""
import itertools, os, random, re

HERE = os.path.dirname(os.path.abspath(__file__))
L, R, D, U, B, F = (-1, 0, 0), (1, 0, 0), (0, -1, 0), (0, 1, 0), (0, 0, -1), (0, 0, 1)
FACES = (L, R, D, U, B, F)
AXIS = {L: 0, R: 0, D: 1, U: 1, B: 2, F: 2}
neg = lambda v: tuple(-a for a in v)

# ---------------------------------------------------------------- places
def _places():
    out = []
    for n in FACES:                       # face by face; inside a face by the two other coordinates
        ax = AXIS[n]
        for a in (-3, -1, 1, 3):
            for b in (-3, -1, 1, 3):
                p = [a, b]; p.insert(ax, 3 * sum(n)); out.append((tuple(p), n))
    return out
PLACES = _places()
AT = {s: i for i, s in enumerate(PLACES)}
corners3 = lambda p: sum(abs(c) == 3 for c in p)
CORNER_ST = [s for s in PLACES if corners3(s[0]) == 3]
CENTRE_ST = [s for s in PLACES if corners3(s[0]) == 1]
WINGS = sorted({s[0] for s in PLACES if corners3(s[0]) == 2})
CORNERS = sorted({s[0] for s in CORNER_ST})
WI = {p: i for i, p in enumerate(WINGS)}
XI = {s: i for i, s in enumerate(CENTRE_ST)}
XPLACE = [AT[s] for s in CENTRE_ST]
XFACE = [FACES.index(s[1]) for s in CENTRE_ST]

# ---------------------------------------------------------------- matrices, turns, symmetries
def matvec(M, v): return tuple(sum(M[r][c] * v[c] for c in range(3)) for r in range(3))
def matmul(A, B_): return tuple(tuple(sum(A[r][k] * B_[k][c] for k in range(3)) for c in range(3)) for r in range(3))
def det(M): return sum(M[0][i] * (M[1][(i + 1) % 3] * M[2][(i + 2) % 3] - M[1][(i + 2) % 3] * M[2][(i + 1) % 3]) for i in range(3))
def quarter(ax):                          # right-handed quarter turn: e_i -> e_j -> -e_i with (i, j) the next two axes
    i, j = (ax + 1) % 3, (ax + 2) % 3
    M = [[0] * 3 for _ in range(3)]; M[ax][ax] = 1; M[j][i] = 1; M[i][j] = -1
    return tuple(map(tuple, M))
ONE = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
def turn_matrix(ax, t):
    M = ONE
    for _ in range(t % 4): M = matmul(quarter(ax), M)
    return M
def place_perm(M, moved=lambda p: True):
    return [AT[(matvec(M, p), matvec(M, n))] if moved(p) else i for i, (p, n) in enumerate(PLACES)]
layer = lambda c: (c + 3) // 2
def block(ax, i, j, t): return place_perm(turn_matrix(ax, t), lambda p: i <= layer(p[ax]) <= j)
MOVES = {(ax, i, j, t): block(ax, i, j, t) for ax in range(3) for i in range(4) for j in range(i, min(i + 2, 4)) for t in (1, 2, 3)}
SYMMETRIES = []                           # all 48 signed permutation matrices
for q in itertools.permutations(range(3)):
    for sg in itertools.product((1, -1), repeat=3):
        SYMMETRIES.append(tuple(tuple(sg[r] if c == q[r] else 0 for c in range(3)) for r in range(3)))
ROTATIONS = [M for M in SYMMETRIES if det(M) == 1]
PP = {M: place_perm(M) for M in SYMMETRIES}

def then(a, b): return [b[x] for x in a]                    # first a, then b (permutations of places)
def inverse(a):
    o = [0] * len(a)
    for i, x in enumerate(a): o[x] = i
    return o
def act(cube, d):                                           # the cube after the turn or rotation d
    o = [None] * 96
    for i, x in enumerate(d): o[x] = cube[i]
    return o
def run(cube, moves):
    for m in moves: cube = act(cube, MOVES[m])
    return cube
def inv(m): return (m[0], m[1], m[2], 4 - m[3])
def name(m): return 'xyz'[m[0]] + str(m[1]) + (str(m[2]) if m[2] > m[1] else '') + ' +2-'[m[3]]
SOLVED = [n for _, n in PLACES]
def odd(p):                                                 # 1 for an odd permutation
    p = list(p); s = 0
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]; p[i], p[j] = p[j], p[i]; s ^= 1
    return s

# ---------------------------------------------------------------- pieces, read from the colours
def cross(a, b): return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
def _wing_frame(p):
    """The wing at p = 3a + 3b + w, |w| = 1.  The two normals are ordered so that a x b = w.  A cubie moves by proper rotations, so the
    sticker on the a side always stays on the a side of the place it reaches."""
    n = [tuple((1 if p[k] > 0 else -1) if k == ax else 0 for k in range(3)) for ax in range(3) if abs(p[ax]) == 3]
    w = tuple(c if abs(c) == 1 else 0 for c in p)
    return (n[0], n[1]) if cross(n[0], n[1]) == w else (n[1], n[0])
WF = {p: _wing_frame(p) for p in WINGS}
WPL = [(AT[(p, WF[p][0])], AT[(p, WF[p][1])]) for p in WINGS]
def _wing_from(a, b): w = cross(a, b); return tuple(3 * a[k] + 3 * b[k] + w[k] for k in range(3))
WID = {(a, b): WI[_wing_from(a, b)] for a in FACES for b in FACES if AXIS[a] != AXIS[b]}
def wing_ids(cube): return [WID.get((cube[a], cube[b]), -1) for a, b in WPL]       # home position (number) of the wing at each position
MATE = [WI[tuple(-c if abs(c) == 1 else c for c in p)] for p in WINGS]              # the other wing (or wing place) of the same edge
def _corner_frame(p):                     # the three normals, right-handed, starting with the U/D one
    s = [(1 if c > 0 else -1) for c in p]; x, y, z = (s[0], 0, 0), (0, s[1], 0), (0, 0, s[2])
    return (y, z, x) if s[0] * s[1] * s[2] > 0 else (y, x, z)
CF = {p: _corner_frame(p) for p in CORNERS}
CPL = [[AT[(p, n)] for n in CF[p]] for p in CORNERS]
CID = {}
for k, p in enumerate(CORNERS):
    for t in range(3): CID[CF[p][t], CF[p][(t + 1) % 3], CF[p][(t + 2) % 3]] = (k, t)
def corner_ids(cube): return [CID.get(tuple(cube[i] for i in pl), (-1, 0)) for pl in CPL]     # (home corner, which of its stickers is on U/D)

# ---------------------------------------------------------------- stage definitions
H2 = [m for m in MOVES if m[3] == 2 or (m[1] == m[2] and m[1] in (0, 3) and m[0] != 2)]
def wing_map(d): return [WI[PLACES[d[a]][0]] for a, _ in WPL]
def centre_map(d): return [XI[PLACES[d[a]]] for a in XPLACE]
def corner_map(d): return [CORNERS.index(PLACES[d[pl[0]]][0]) for pl in CPL]
WM = {m: wing_map(d) for m, d in MOVES.items()}
XM = {m: centre_map(d) for m, d in MOVES.items()}
WR = {M: wing_map(PP[M]) for M in SYMMETRIES}
XR = {M: centre_map(PP[M]) for M in SYMMETRIES}
def img(d, s): return frozenset(d[i] for i in s)
def orbit(x, maps):
    seen = {x}; todo = [x]
    while todo:
        a = todo.pop()
        for d in maps:
            b = d[a] if isinstance(a, int) else img(d, a)
            if b not in seen: seen.add(b); todo.append(b)
    return seen
LOW = frozenset(orbit(0, [WM[m] for m in H2])); HIGH = frozenset(range(24)) - LOW
spots = lambda *f: frozenset(i for i, s in enumerate(CENTRE_ST) if s[1] in f)
UD, RL, FB = spots(U, D), spots(R, L), spots(F, B)
P12 = frozenset(orbit(spots(B), [XM[m] for m in H2]))

# ---------------------------------------------------------------- the coding of merged_stage3.cpp, from its source: (pi, column)
_E = lambda i: abs(WINGS[i][1]) == 1
LO = [i for i in range(24) if i in LOW and _E(i)] + [i for i in range(24) if i in LOW and not _E(i)]
HI = [MATE[i] for i in LO]
LOI = {p: k for k, p in enumerate(LO)}; HII = {p: k for k, p in enumerate(HI)}
_bits = lambda s: sum(1 << i for i in s)
_four = lambda sp: {m: k for k, m in enumerate(sorted(_bits(c) for c in itertools.combinations(sorted(sp), 4)))}
UDX, RLX = _four(UD), _four(RL); FBX = {m: k for k, m in enumerate(sorted(_bits(p) for p in P12))}
def colour_mask(cube, *cols): return sum(1 << i for i, a in enumerate(XPLACE) if cube[a] in cols)
def encode(cube):
    """(pi, column) of a cube that satisfies the entry conditions of merged stage 3, else None."""
    w = wing_ids(cube); at = [-1] * 24
    for pos, h in enumerate(w):
        if h < 0 or at[h] >= 0: return None
        at[h] = pos
    mates = [at[MATE[w[p]]] for p in LO]
    if any(m in LOW for m in mates): return None
    pi = tuple(HII[m] for m in mates)
    d, l, b = colour_mask(cube, D), colour_mask(cube, L), colour_mask(cube, B)
    if odd(pi) or d not in UDX or l not in RLX or b not in FBX: return None
    if colour_mask(cube, D, U) != _bits(UD) or colour_mask(cube, L, R) != _bits(RL): return None
    edge = [LOI[w[p]] if w[p] in LOI else HII[w[p]] for p in LO]             # which edge the wing at each LOW place belongs to
    corner = [k for k, _ in corner_ids(cube)]
    return pi, ((UDX[d] * 70 + RLX[l]) * 12 + FBX[b]) * 2 + (odd(edge) ^ odd(corner))

def random_corners(rng, parity=None):
    while True:
        p = list(range(8)); rng.shuffle(p)
        if parity is None or odd(p) == parity: break
    t = [rng.randrange(3) for _ in range(8)]; t[0] = (t[0] - sum(t)) % 3
    return list(zip(p, t))
def build(wing_at, colour_at, corners):
    """A cube from its pieces: home number of the wing at each position, colour of each centre spot, (corner, twist) at each corner place."""
    c = [None] * 96
    for pos, h in enumerate(wing_at):
        for k in (0, 1): c[WPL[pos][k]] = WF[WINGS[h]][k]
    for i, a in enumerate(XPLACE): c[a] = colour_at[i]
    for pl, (h, t) in zip(CPL, corners):
        for k in range(3): c[pl[k]] = CF[CORNERS[h]][(k + t) % 3]
    return c
_inv = lambda dct: {v: k for k, v in dct.items()}
UDM, RLM, FBM = _inv(UDX), _inv(RLX), _inv(FBX)
def decode(pi, col, rng):
    """A random real cube with this code: random edges, a random even set of flipped edges, random corners of the right parity."""
    bit, fb, rl, ud = col % 2, col // 2 % 12, col // 24 % 70, col // 1680
    edge = list(range(12)); rng.shuffle(edge)
    flip = [rng.randrange(2) for _ in range(12)]; flip[0] ^= sum(flip) % 2
    w = [None] * 24
    for j in range(12):
        h = (HI if flip[j] else LO)[edge[j]]; w[LO[j]] = h; w[HI[pi[j]]] = MATE[h]
    col_at = [None] * 24
    for i in range(24):
        if i in UD: col_at[i] = D if UDM[ud] >> i & 1 else U
        elif i in RL: col_at[i] = L if RLM[rl] >> i & 1 else R
        else: col_at[i] = B if FBM[fb] >> i & 1 else F
    return build(w, col_at, random_corners(rng, odd(edge) ^ bit))

# ---------------------------------------------------------------- is the cube a solvable 3x3x3?
def reduced_problem(cube):
    """'' if all edges are paired and all faces have one centre colour and the result is a solvable 3x3x3, else what is wrong."""
    cen = {}
    for i, a in enumerate(XPLACE):
        if cen.setdefault(PLACES[a][1], cube[a]) != cube[a]: return 'centres not solved'
    if len(set(cen.values())) != 6 or any(cen[neg(n)] != neg(cen[n]) for n in cen) or cross(cen[R], cen[U]) != cen[F]: return 'impossible centres'
    # turn the cube so that every centre colour is at home; then edges and corners are read in the home frame
    M = next(M for M in ROTATIONS if all(matvec(M, n) == cen[n] for n in cen)); cube = act(cube, PP[M])
    w = wing_ids(cube)
    if sorted(w) != list(range(24)): return 'impossible wings'
    if any(w[MATE[i]] != MATE[w[i]] for i in range(24)): return 'edges not paired'
    c = corner_ids(cube)
    if sorted(k for k, _ in c) != list(range(8)): return 'impossible corners'
    if sum(t for _, t in c) % 3: return 'corner twist'
    e = [LOI.get(w[p], HII.get(w[p])) for p in LO]
    if odd(e) != odd([k for k, _ in c]): return 'permutation parity'
    # an edge is flipped when its U/D sticker (F/B sticker for middle edges) is not on the U/D (F/B) side
    flips = 0
    for pos in LO:
        rank = lambda n: {1: 0, 2: 1, 0: 2}[AXIS[n]]
        a, b = WF[WINGS[pos]]; ca, cb = cube[AT[(WINGS[pos], a)]], cube[AT[(WINGS[pos], b)]]
        flips += (rank(a) < rank(b)) != (rank(ca) < rank(cb))
    return 'edge flip' if flips % 2 else ''

# ---------------------------------------------------------------- comparison with up4.h
def check_up4(path=os.path.join(HERE, '..', 'up4.h')):
    rows = [[int(x) for x in re.findall(r'-?\d+', l)] for l in open(path) if re.match(r'\{-?\d+,', l)]
    mv = [r for r in rows if len(r) == 76]; sy = [r for r in rows if len(r) == 73]
    assert len(mv) == 63 and len(sy) == 48
    cs = {s: i for i, s in enumerate(CORNER_ST)}
    corner_st = lambda d: [cs[PLACES[d[AT[s]]]] for s in CORNER_ST]
    for r in mv:
        d = MOVES[tuple(r[:4])]
        assert r[4:28] == corner_st(d) and r[28:52] == wing_map(d) and r[52:76] == centre_map(d), r[:4]
    for r, M in zip(sy, SYMMETRIES):
        d = PP[M]
        assert r[0] == det(M) and r[1:25] == corner_st(d) and r[25:49] == wing_map(d) and r[49:73] == centre_map(d)
    const = {}
    for l in open(path):
        m = re.match(r'static const uint8_t (\w+)\[24\]=\{([\d,]+)\}', l)
        if m: const[m.group(1)] = [int(x) for x in m.group(2).split(',')]
    assert const['PARTNER'] == MATE and const['FACE'] == XFACE and const['WCLASS'] == [0 if i in LOW else 1 for i in range(24)]
    assert const['WE'] == [int(_E(i)) for i in range(24)] and const['CCUB'] == [CORNERS.index(s[0]) for s in CORNER_ST]
    return len(mv), len(sy)

if __name__ == '__main__':
    rng = random.Random(1)
    print('up4.h: %d block moves, %d symmetries and all constants agree with the sticker model' % check_up4())
    assert len(H2) == 29 and len(LOW) == 12 and all(MATE[i] in HIGH for i in LOW) and len(P12) == 12
    assert encode(SOLVED) is not None and reduced_problem(SOLVED) == ''
    # piece reading against sticker turns, and build() against reading
    for _ in range(300):
        mv = [rng.choice(list(MOVES)) for _ in range(30)]; c = run(SOLVED, mv); w = list(range(24)); d = list(range(96))
        for m in mv: d = then(d, MOVES[m])
        at = wing_map(d); ids = wing_ids(c)
        assert all(ids[at[h]] == h for h in range(24))
        cor = corner_ids(c); assert sum(t for _, t in cor) % 3 == 0
        assert build(ids, [c[a] for a in XPLACE], cor) == c
    # legality test: every 3x3x3 position is accepted, and each kind of defect is named
    outer = [(a, k, k, t) for a in range(3) for k in (0, 3) for t in (1, 2, 3)]
    for _ in range(300):
        c = run(SOLVED, [rng.choice(outer) for _ in range(40)]); assert reduced_problem(c) == '' and reduced_problem(act(c, PP[rng.choice(ROTATIONS)])) == ''
        w, cor, col = wing_ids(c), corner_ids(c), [c[a] for a in XPLACE]
        i = rng.randrange(24); j = MATE[i]; w2 = w[:]; w2[i], w2[j] = w[j], w[i]; assert reduced_problem(build(w2, col, cor)) == 'edge flip'
        k = rng.randrange(24)
        if k not in (i, j):
            w3 = w[:]; w3[i], w3[k] = w[k], w[i]; w3[j], w3[MATE[k]] = w[MATE[k]], w[j]
            assert reduced_problem(build(w3, col, cor)) in ('permutation parity', 'edge flip')
        cor2 = cor[:]; cor2[0] = (cor[0][0], (cor[0][1] + 1) % 3); assert reduced_problem(build(w, col, cor2)) == 'corner twist'
    print('piece reading, building and the 3x3x3 legality test pass on 300 random cubes each')
