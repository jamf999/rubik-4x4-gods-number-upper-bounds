#!/usr/bin/env python3
"""Replays on coloured stickers.  Python only, nothing shared with the C++ programs: every turn is made by rotating coordinates.

  replay.py full EXAMPLES SOLVED...   complete solutions: scrambled cube -> stage 1 / stage 2 / stage 3 -> a legal 3x3x3
        EXAMPLES: written by examples.cpp;  SOLVED: output of "s3 solve" for the last column of EXAMPLES, in the same order
        options: --most3 K (limit for stage 3), --cost12 K (limit for stages 1 + 2), --exact1 7 (stage 1 must have this length)
  replay.py states SOLVED MOST        stage 3 states as cubes: each solution has at most MOST moves and ends at a legal 3x3x3
  replay.py self                      negative tests: broken cubes have to be refused

A cube is a list of 96 colours (0 L, 1 R, 2 D, 3 U, 4 B, 5 F).  A sticker = (place of the cubie, outward normal), coordinates -3, -1, 1, 3.
Cost: one per block turn.  A turn of the whole cube is free.  A compound R L' is played as the block turn of the two inner layers + a turn of the cube.
"""
import itertools, random, sys

CO = (-3, -1, 1, 3)


def rot(v, ax, t):
    i, j = (ax + 1) % 3, (ax + 2) % 3
    v = list(v)
    for _ in range(t % 4):
        v[i], v[j] = -v[j], v[i]
    return tuple(v)


STK = []
for ax in range(3):
    for s in (-1, 1):
        for a in CO:
            for b in CO:
                p, n = [0] * 3, [0] * 3
                p[ax] = 3 * s
                p[1 if ax == 0 else 0] = a
                p[1 if ax == 2 else 2] = b
                n[ax] = s
                STK.append((tuple(p), tuple(n)))
IDX = {s: i for i, s in enumerate(STK)}
big = lambda p: sum(abs(x) == 3 for x in p)
CEN = [i for i, s in enumerate(STK) if big(s[0]) == 1]
WING = sorted({s[0] for s in STK if big(s[0]) == 2})
CORNER = sorted({s[0] for s in STK if big(s[0]) == 3})
face = lambda n: next(2 * k + (n[k] > 0) for k in range(3) if n[k])
SOLVED = [face(s[1]) for s in STK]


def turn_perm(ax, lo, hi, t):
    """where every sticker goes when the layers lo..hi of an axis turn by t quarters"""
    out = []
    for p, n in STK:
        if lo <= (p[ax] + 3) // 2 <= hi:
            p, n = rot(p, ax, t), rot(n, ax, t)
        out.append(IDX[p, n])
    return out


def play(col, perm):
    new = [None] * 96
    for i, j in enumerate(perm):
        new[j] = col[i]
    return new


# numbering of the moves: axis, first layer, last layer (the same or the next), quarters 1..3
BLOCK = [(ax, i, j, t) for ax in range(3) for i in range(4) for j in range(i, min(i + 2, 4)) for t in (1, 2, 3)]
BLOCK_PERM = [turn_perm(*m) for m in BLOCK]
assert len(BLOCK) == 63
# numbering of the symmetries: order of the axes, then the signs
SYM = []
for order in itertools.permutations(range(3)):
    for s in range(8):
        SYM.append([(order[k], -1 if s >> (2 - k) & 1 else 1) for k in range(3)])


def sym_perm(k):
    f = lambda v: tuple(sg * v[a] for a, sg in SYM[k])
    e = [f(v) for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    det = sum(e[0][i] * (e[1][(i + 1) % 3] * e[2][(i + 2) % 3] - e[1][(i + 2) % 3] * e[2][(i + 1) % 3]) for i in range(3))
    assert det == 1, "not a turn of the cube but a mirror image"
    return [IDX[f(p), f(n)] for p, n in STK]


# compounds: outer layers 0 and 3 of axis x or y, both by t = 1 or 3
COMP = [(ax, t) for ax in (0, 1) for t in (1, 3)]
COMP_PERM = []
for ax, t in COMP:
    inner, whole = turn_perm(ax, 1, 2, 4 - t), turn_perm(ax, 0, 3, t)
    both = [whole[j] for j in inner]
    l, r = turn_perm(ax, 0, 0, t), turn_perm(ax, 3, 3, t)
    assert both == [r[j] for j in l]  # one block turn and a turn of the cube = both outer layers, on all 96 stickers
    COMP_PERM.append((inner, whole))


def parity(p):
    p, s = list(p), 0
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]
            p[i], p[j] = p[j], p[i]
            s ^= 1
    return s


ROTATIONS = []
for k in range(48):
    try:
        ROTATIONS.append(sym_perm(k))
    except AssertionError:
        pass
assert len(ROTATIONS) == 24


def legal3(col):
    """None if the cube is a reduced 4x4x4 whose 3x3x3 can be solved by turning faces, else the reason"""
    for k in range(6):
        if len({col[i] for i in CEN if SOLVED[i] == k}) != 1:
            return "a face with two centre colours"
    centre = {k: next(col[i] for i in CEN if SOLVED[i] == k) for k in range(6)}
    # the cube is turned until the centres stand as on the solved cube
    for r in ROTATIONS:
        c = play(col, r)
        if all(c[i] == SOLVED[i] for i in CEN):
            break
    else:
        return "the centres are not in the order of the solved cube"
    at = {}
    for i, (p, n) in enumerate(STK):
        at.setdefault(p, {})[n] = c[i]
    # edges: the two wings of an edge show the same colours on the same faces
    norm = lambda p: [tuple((1 if x > 0 else -1) if k == j else 0 for k in range(3)) for j, x in enumerate(p) if abs(x) == 3]
    edges = sorted({tuple(0 if abs(x) == 1 else x for x in w) for w in WING})
    perm, flips = [], 0
    home = {frozenset(face(n) for n in norm(e)): i for i, e in enumerate(edges)}
    # reference face of an edge: U or D if it has one, else B or F
    ref = lambda faces: next((f for f in faces if f in (2, 3)), None) if any(f in (2, 3) for f in faces) else next(f for f in faces if f in (4, 5))
    for e in edges:
        two = [w for w in WING if tuple(0 if abs(x) == 1 else x for x in w) == e]
        a, b = at[two[0]], at[two[1]]
        if a != b:
            return "an edge whose two wings do not match"
        s = frozenset(a.values())
        if s not in home:
            return "an edge that does not exist"
        perm.append(home[s])
        here = ref([face(n) for n in a])
        flips ^= a[next(n for n in a if face(n) == here)] != ref(list(a.values()))
    if sorted(perm) != list(range(12)):
        return "an edge twice"
    # corners
    cperm, twist = [], 0
    chome = {frozenset(face(n) for n in norm(q)): i for i, q in enumerate(CORNER)}
    for q in CORNER:
        s = frozenset(at[q].values())
        if s not in chome:
            return "a corner that does not exist"
        cperm.append(chome[s])
        # the three stickers in clockwise order, starting with U or D
        ns = norm(q)
        x, y, z = ns
        cr = (x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0])
        right = sum(cr[i] * z[i] for i in range(3)) == 1
        cyc = [y, x, z] if right else [y, z, x]  # ns[1] is the U/D normal
        got = [at[q][n] for n in cyc]
        hq = CORNER[chome[s]]
        hn = norm(hq)
        x, y, z = hn
        cr = (x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0])
        right = sum(cr[i] * z[i] for i in range(3)) == 1
        want = [face(n) for n in ([y, x, z] if right else [y, z, x])]
        k = next((k for k in range(3) if [got[(k + j) % 3] for j in range(3)] == want), None)
        if k is None:
            return "a mirrored corner"
        twist += k
    if sorted(cperm) != list(range(8)):
        return "a corner twice"
    if twist % 3:
        return "the twists of the corners do not add up"
    if flips:
        return "an odd number of flipped edges"
    if parity(perm) != parity(cperm):
        return "parity of edges and corners differ"
    return None


# LOW = one orbit of the wing places under half turns and quarter turns of L, R, D, U
H2 = [m for m in range(63) if BLOCK[m][3] == 2 or (BLOCK[m][1] == BLOCK[m][2] and BLOCK[m][1] in (0, 3) and BLOCK[m][0] != 2)]
assert len(H2) == 29


def wing_to(perm, w):
    i = next(i for i, s in enumerate(STK) if s[0] == w)
    return STK[perm[i]][0]


LOW, todo = {WING[0]}, [WING[0]]
while todo:
    w = todo.pop()
    for m in H2:
        x = wing_to(BLOCK_PERM[m], w)
        if x not in LOW:
            LOW.add(x)
            todo.append(x)
assert len(LOW) == 12
partner = lambda w: tuple(-x if abs(x) == 1 else x for x in w)


def after1(col):
    """stage 1: one pair of opposite colours is on the B and F faces"""
    return any({col[i] // 2 for i in CEN if SOLVED[i] // 2 == 2} == {k} for k in range(3))


def after2(col):
    """stage 2: every pair of colours on one axis; of the two wings of every edge one is on LOW, the other on HIGH"""
    for ax in range(3):
        if len({col[i] // 2 for i in CEN if SOLVED[i] // 2 == ax}) != 1:
            return False
    at = {}
    for i, (p, n) in enumerate(STK):
        at.setdefault(p, []).append(col[i])
    return len({frozenset(at[w]) for w in LOW}) == 12


def apply(col, tok):
    """returns the new cube and the cost"""
    k = int(tok[1:])
    if tok[0] == 'm':
        return play(col, BLOCK_PERM[k]), 1
    if tok[0] == 'c':
        return play(play(col, COMP_PERM[k][0]), COMP_PERM[k][1]), 1
    if tok[0] == 'r':
        return play(col, sym_perm(k)), 0
    raise ValueError(tok)


def solved_lines(names):
    for n in names:
        with open(n) as f:
            for line in f:
                s, m = line.split(':')
                yield tuple(map(int, s.split())), None if 'none' in m else [f"m{x}" if int(x) < 63 else f"c{int(x) - 63}" for x in m.split()]


def opt(name, default):
    if name in sys.argv:
        i = sys.argv.index(name)
        v = int(sys.argv[i + 1])
        del sys.argv[i:i + 2]
        return v
    return default


def full():
    most3, cost12, exact1 = opt('--most3', 14), opt('--cost12', 99), opt('--exact1', None)
    ex, sol = open(sys.argv[2]).read().splitlines(), list(solved_lines(sys.argv[3:]))
    assert len(ex) == len(sol), (len(ex), len(sol))
    best, hist, compounds = {}, {}, 0
    for line, (state, moves) in zip(ex, sol):
        num, cols, toks, st = line.split('|')
        num = int(num)
        best.setdefault(num, None)
        assert tuple(map(int, st.split())) == state
        if moves is None or len(moves) > most3:
            continue
        col = list(map(int, cols.split()))
        assert sorted(col) == sorted(SOLVED)
        stage, cost, lens = 0, 0, [0, 0, 0]
        for t in toks.split():
            if t == '/':
                assert (after1, after2)[stage](col), f"cube {num}: stage {stage + 1} does not end where it should"
                stage += 1
                continue
            col, c = apply(col, t)
            lens[stage] += c
            compounds += t[0] == 'c'
        assert stage == 2
        for t in moves:
            col, c = apply(col, t)
            lens[2] += c
            compounds += t[0] == 'c'
        why = legal3(col)
        assert why is None, f"cube {num}: {why}"
        assert lens[0] + lens[1] <= cost12 and lens[2] <= most3 and sum(lens) <= 29 and (exact1 is None or lens[0] == exact1), lens
        if best[num] is None or sum(lens) < sum(best[num]):
            best[num] = lens
    for num, l in best.items():
        assert l is not None, f"cube {num} has no solution within the limits"
        hist[tuple(l)] = hist.get(tuple(l), 0) + 1
    for l, n in sorted(hist.items()):
        print(f"  {l[0]} + {l[1]} + {l[2]} = {sum(l)} moves: {n} cubes")
    print(f"RESULT replay full: {len(best)} cubes, all at a legal 3x3x3 after at most {max(sum(l) for l in best.values())} block turns; {compounds} compounds played")


def wing_colours(home):
    return {n: face(n) for p, n in STK if p == home}


def cube_of(state):
    """a real cube in a given stage 3 state: edge k has its low wing at the k-th LOW place, its high wing at the partner of the P[k]-th"""
    P, u, r, f, b = state[:12], *state[12:]
    low = sorted(LOW)
    col = [None] * 96
    # how the stickers of a wing lie at another place: follow the wing with turns
    global WAY
    try:
        WAY
    except NameError:
        WAY = {}
        for h in WING:
            st = [i for i, s in enumerate(STK) if s[0] == h]
            seen, todo = {h: st}, [h]
            while todo:
                w = todo.pop()
                for p in BLOCK_PERM:
                    x = [p[i] for i in seen[w]]
                    q = STK[x[0]][0]
                    if q not in seen:
                        seen[q] = x
                        todo.append(q)
            WAY[h] = seen
    for k in range(12):
        for home, place in ((low[k], low[k]), (partner(low[k]), partner(low[P[k]]))):
            for i, j in zip([i for i, s in enumerate(STK) if s[0] == home], WAY[home][place]):
                col[j] = SOLVED[i]
    for i, s in enumerate(STK):
        if big(s[0]) == 3:
            col[i] = SOLVED[i]
    if b:  # two corners change places: the outer layer x = -3 is turned, then one sees which corner cycle is odd; a quarter turn of a face is odd
        p = turn_perm(0, 0, 0, 1)
        old = col[:]
        for i, s in enumerate(STK):
            if big(s[0]) == 3:
                col[p[i]] = old[i]
    for k, i in enumerate(CEN):  # spots 0-7 L, R; 8-15 D, U; 16-23 B, F
        g, bit = k // 8, k % 8
        col[i] = 2 * g + (0 if (r, u, f)[g] >> bit & 1 else 1)
    return col


def states():
    most, n, longest, comp = int(sys.argv[3]), 0, {}, 0
    distinct = set()
    for state, moves in solved_lines([sys.argv[2]]):
        assert moves is not None and len(moves) <= most, state
        col = cube_of(state)
        assert after2(col)
        distinct.add(tuple(col))
        for t in moves:
            assert t[0] == 'c' or int(t[1:]) in H2
            col, _ = apply(col, t)
            comp += t[0] == 'c'
        why = legal3(col)
        assert why is None, (state, why)
        n += 1
        longest[len(moves)] = longest.get(len(moves), 0) + 1
    print(f"RESULT replay states: {n} states ({len(distinct)} different cubes) solved to a legal 3x3x3; lengths {longest}; {comp} compounds played")


def self_test():
    rnd = random.Random(3)
    outer = [m for m in range(63) if BLOCK[m][1] == BLOCK[m][2] and BLOCK[m][1] in (0, 3)]
    half = [m for m in range(63) if BLOCK[m][3] == 2 and BLOCK[m][1:3] in ((0, 1), (1, 2), (2, 3))]
    refused = {}
    good = 0
    for z in range(150):
        col = SOLVED[:]
        for _ in range(40):
            col = play(col, BLOCK_PERM[rnd.choice(outer)])
        col = play(col, rnd.choice(ROTATIONS))
        assert legal3(col) is None
        good += 1
        P = lambda p: [i for i, s in enumerate(STK) if s[0] == p]
        # a twisted corner, a flipped edge, two edges exchanged, two corners exchanged, one wing pair broken, two centres exchanged, all centres mirrored
        c = col[:]
        q = P(rnd.choice(CORNER))
        c[q[0]], c[q[1]], c[q[2]] = c[q[1]], c[q[2]], c[q[0]]
        bad = {"twisted corner": c}
        c = col[:]
        w = rnd.choice(WING)
        for x in (w, partner(w)):
            i, j = P(x)
            c[i], c[j] = c[j], c[i]
        bad["flipped edge"] = c
        c = col[:]
        i, j = P(w)
        c[i], c[j] = c[j], c[i]
        bad["one wing flipped"] = c
        c = col[:]
        # exchange the cubies of the edges x = y = -3 and x = 3, y = -3 (all free coordinates): mirror images are avoided by keeping D on D
        for zc in (-1, 1):
            a, b2 = P((-3, -3, zc)), P((3, -3, zc))
            fa = {face(STK[i][1]): i for i in a}
            fb = {face(STK[i][1]): i for i in b2}
            c[fa[2]], c[fb[2]] = c[fb[2]], c[fa[2]]
            c[fa[0]], c[fb[1]] = c[fb[1]], c[fa[0]]
        bad["two edges exchanged"] = c
        c = col[:]
        i, j = rnd.sample([i for i in CEN], 2)
        while c[i] == c[j]:
            i, j = rnd.sample([i for i in CEN], 2)
        c[i], c[j] = c[j], c[i]
        bad["two centres exchanged"] = c
        c = col[:]
        a, b2 = [i for i in CEN if SOLVED[i] == 0], [i for i in CEN if SOLVED[i] == 1]
        for i, j in zip(a, b2):
            c[i], c[j] = c[j], c[i]
        bad["left and right centres exchanged"] = c
        c = play(col, BLOCK_PERM[next(m for m in range(63) if BLOCK[m] == (0, 1, 1, 1))])
        bad["one slice turned"] = c
        for k, c in bad.items():
            why = legal3(c)
            assert why is not None, k
            refused.setdefault(k, {}).setdefault(why, 0)
            refused[k][why] += 1
    for k, v in refused.items():
        print(f"  {k}: refused ({', '.join(f'{a}: {b}' for a, b in v.items())})")
    # block turns against the solved cube: every move followed by its inverse
    for m, (ax, i, j, t) in enumerate(BLOCK):
        assert play(play(SOLVED, BLOCK_PERM[m]), BLOCK_PERM[BLOCK.index((ax, i, j, 4 - t))]) == SOLVED
    assert half
    print(f"RESULT replay self: {good} legal cubes accepted, all broken ones refused")


if __name__ == '__main__':
    {'full': full, 'states': states, 'self': self_test}[sys.argv[1]]()
