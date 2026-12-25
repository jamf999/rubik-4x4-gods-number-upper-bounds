#!/usr/bin/env python3
"""Do the definitions of the Lean project say what the programs mean?  Test on 200 + 516 complete solutions.

programs/upper/zg8_review/finish_solutions.txt holds 200 positions with their solutions along the route 7 + 8 + 14 + 20 of
the bound BTM <= 49 (100 random cubes, 60 at the greatest stage 1 distance, 40 with the hardest wing pairings).  They were
written by the programs of the recheck.  Here every solution is played in the cube model of the Lean project, and after
each stage the Lean definition of the goal of that stage is evaluated, in Python: OnAxis, AtGoal2, Ready (with the
renaming of the colours, the flips and the last sign), Goal3 and Solved.  Controls: a solution without its last stage 3 move,
and one with the wrong last sign, must fail.

programs/upper/sstm51_review/solutions.txt holds 516 positions, as the colours of the 96 stickers, with complete solutions for
the bound SSTM <= 51: 154 by targets, 106 by good columns and 256 by certificates.  They are tested in the same way, each
stage in the frame that the definitions allow (a rotation of the cube is free): the goal of stage 1 (Target; or OnAxis, followed by at
most 9 of the moves T28s), AtGoal2, Ready, the moves T20s and Goal3, Solved."""
import itertools, os, sys
import lean_model as L
HERE = os.path.dirname(os.path.abspath(__file__))
Z = os.path.join(HERE, "..", "programs", "upper", "zg8_review")
mul = lambda h, g: [[h[c][g[c][i]] for i in range(24)] for c in range(4)]
ONE = [list(range(24)) for _ in range(4)]
inv = lambda p: [p.index(i) for i in range(24)]
FACE3 = [L.face(3, i) for i in range(24)]
WING = {tuple(L.lay(a, 1, i) for a in range(3)): i for i in range(24)}
CENTRE = {(tuple(L.lay(a, 3, i) for a in range(3)), L.face(3, i)): i for i in range(24)}
# colours of the review: 0 F, 1 B, 2 R, 3 L, 4 U, 5 D
REVIEW = [5, 4, 1, 0, 3, 2]
def parse(s):
    a, t, d = "xyz".index(s[0].lower()), {"+": 1, "2": 2, "-": 3}[s[-1]], [int(x) for x in s[1:-1]]
    return (a, tuple(t if l in d else 0 for l in range(4)))
def geometry():
    cen, win = {}, {}
    for line in open(os.path.join(Z, "finish_geometry.txt")):
        f = line.split(); v = [int(x) for x in f[2:]]; lay = tuple((x + 3) // 2 for x in v[:3])
        if f[0] == "wing": win[int(f[1])] = WING[lay]
        else: k = next(k for k in range(3) if v[3 + k]); cen[int(f[1])] = CENTRE[lay, 2 * k + (v[3 + k] > 0)]
    return cen, win
CEN, WIN = geometry()
TURN = {}
def gam(m):
    if m not in TURN: TURN[m] = L.turn(*m)
    return TURN[m]
def start(f):
    if f[1] != "-":
        g = ONE
        for s in f[1].split(): g = mul(gam(parse(s)), g)
        return g
    col, pos = ([int(x) for x in f[k].split()] for k in (2, 3))
    w = [0] * 24
    for i, j in enumerate(pos): w[WIN[i]] = WIN[j]
    home = {k: [i for i in range(24) if FACE3[i] == k] for k in range(6)}; x = [0] * 24
    for i, c in enumerate(col): x[home[REVIEW[c]].pop()] = CEN[i]
    return [list(range(24)), w, list(w), x]

def colours(g): v = inv(g[3]); return [FACE3[v[i]] for i in range(24)]
def pairing(g): v = inv(g[1]); return [g[1][L.mate[v[i]]] for i in range(24)]
def on_axis(c, P, X): return all((c[i] // 2 == P) == (FACE3[i] // 2 == X) for i in range(24))
def pattern(c, P): return frozenset(i for i in L.SPOTS[2] if c[i] == 2 * P) in P12
P12 = L.patterns12()
def at_goal2(g):
    """AtGoal2: which pair P, or None.  A legal naming exists iff every wing pair has one wing on a LOW place, and the map
    LOW -> HIGH that the pairs define has, compared with `mate`, the sign of the wing permutation"""
    c, M = colours(g), pairing(g)
    if any(L.low(M[i]) for i in L.LOW) or L.perm_sign(g[1]) != 1: return None
    phi = [i if L.low(i) else M[L.mate[i]] for i in range(24)]            # phi * mate * phi^-1 = M, phi the identity on LOW
    if L.perm_sign(phi) != 1: return None
    for P in range(3):
        if on_axis(c, P, 2) and all(any(on_axis(c, Q, X) for X in range(3)) for Q in range(3)) and pattern(c, P): return P
    return None
Q1 = [gam((b, (1, 1, 1, 1))) for b in range(3)]
def rot_of(l):
    g = ONE
    for b in reversed(l): g = mul(Q1[b], g)
    return g
WORDS = [rot_of(l) for l in ((), (0,), (1,), (2,), (0, 1), (1, 0))]
def ready_state(q):
    """the state (M, c, b) of merged stage 3 in the definition Ready, or None"""
    for r in WORDS:
        h = mul(q, r); c = colours(h)
        if all(on_axis(c, X, X) for X in range(3)) and pattern(c, 2): break
    else: return None
    eps = [i if L.low(h[1][i]) == L.low(i) else L.mate[i] for i in range(24)]
    if sorted(eps) != list(range(24)) or L.perm_sign(eps) != 1: return None
    a = [h[1][eps[i]] for i in range(24)]
    if any(L.low(a[i]) != L.low(i) for i in range(24)): return None
    return pairing(q), c, L.perm_sign([a[i] if L.low(i) else i for i in range(24)]) * L.perm_sign(h[0])
HALF = [FACE3] + [[FACE3[gam((a, (2, 2, 2, 2)))[3][i]] for i in range(24)] for a in range(3)]
def goal3(st, w):
    M, c, b = st
    for m in w:
        g = gam(m); v, x = inv(g[1]), inv(g[3])
        M = [g[1][M[v[i]]] for i in range(24)]; c = [c[x[i]] for i in range(24)]; b *= L.chi(m[1])
    return M == L.mate and b == 1 and c in HALF
def solved(g):
    s = [[L.face(c, inv(g[c])[i]) for i in range(24)] for c in range(4)]
    return all(len({s[c][i] for c in range(4) for i in range(24) if L.face(c, i) == k}) == 1 for k in range(6))

BTM, T47, T33 = set(L.blocks("IsBTM")), set(L.moves("T47")), set(L.moves("T33"))
FACES = {(a, tuple(t if l == o else 0 for l in range(4))) for a in range(3) for o in (0, 3) for t in (1, 2, 3)}
# ---- SSTM
SINGLE = [(u // 12, tuple(u % 3 + 1 if l == u // 3 % 4 else 0 for l in range(4))) for u in range(36)]
KEY = {str((gam(m)[1], gam(m)[3])): m for m in SINGLE}
ROT24 = L.rotations(); ROTI = [[inv(p) for p in r] for r in ROT24]
SEEN = [{m: KEY[str((mul(mul(r, gam(m)), ri)[1], mul(mul(r, gam(m)), ri)[3]))] for m in SINGLE} for r, ri in zip(ROT24, ROTI)]
T28s, T20s = set(L.moves("T28s")), set(L.moves("T20s"))
def target(c, p, P): return p == 1 and pattern(c, P) and all(any(on_axis(c, Q, X) for X in range(3)) for Q in range(3))

KEY96 = {(tuple(L.lay(a, c, i) for a in range(3)), L.face(c, i)): (c, i) for c in range(4) for i in range(24)}
def sticker(n):
    """the place of the model that is sticker n of the review: 16 d + 4 (coordinate a+1) + (coordinate a+2), d = 2 a + (side)"""
    d, u, v = n // 16, n // 4 % 4, n % 4; a = d // 2; x = [0] * 3
    x[a], x[(a + 1) % 3], x[(a + 2) % 3] = 3 * (d % 2), u, v
    return KEY96[tuple(x), d]
def corner(i, look): return frozenset(look[j] for j in range(24) if all(L.lay(a, 0, j) == L.lay(a, 0, i) for a in range(3))), look[i]
def from_colours(text):
    """an element of the group that has these colours; the centres of one colour are not distinguished"""
    s = [[None] * 24 for _ in range(4)]
    for n, k in enumerate(text): c, i = sticker(n); s[c][i] = int(k)
    F = [[L.face(c, i) for i in range(24)] for c in range(4)]
    cor = {corner(j, s[0]): j for j in range(24)}; win = {(s[1][j], s[2][j]): j for j in range(24)}
    w = [win[F[1][i], F[2][i]] for i in range(24)]; home = {k: [j for j in range(24) if s[3][j] == k] for k in range(6)}
    return [[cor[corner(i, F[0])] for i in range(24)], w, list(w), [home[k].pop() for k in F[3]]]
def sstm():
    lines = open(os.path.join(Z, "..", "sstm51_review", "solutions.txt")).read().splitlines()
    ctrl, most = 0, {}
    for line in lines:
        head, cols, w = (x.split() for x in line.split("|")); route, n12, n3, n4 = head[1], *map(int, head[2:5])
        g = from_colours(cols[0]); w = [(int(m[0]), tuple(int(m[2]) if l == int(m[1]) else 0 for l in range(4))) for m in w]
        w12, w3, w4 = w[:n12], w[n12:n12 + n3], w[n12 + n3:]
        assert len(w4) == n4 and n12 <= 16 and n3 <= 15 and n4 <= 20 and set(w) <= set(SINGLE) and set(w4) <= FACES, "lengths and moves"
        first, second, ok = {"p12": ((0, 9), 7), "zg9": ((0, 7), 9), "cert": ((10, 11), 6)}[route] + (False,)
        for k in range(n12 + 1):                                                 # the end of stage 1 is not marked in the file
            for r, seen in zip(ROT24, SEEN) if not ok and first[0] <= k <= first[1] and n12 - k <= min(second, 16 - k) else ():
                q = mul(r, g); c, p = colours(q), L.perm_sign(q[1])
                for P in range(3):
                    if on_axis(c, P, 2): ok |= {seen[m] for m in w12[k:]} <= T28s if route == "zg9" else target(c, p, P)
            if k < n12: g = mul(gam(w12[k]), g)
        assert ok, "end of stage 1"
        ok = False
        for r, seen in zip(ROT24, SEEN):
            q = mul(r, g)
            if at_goal2(q) is None: continue
            st, v = ready_state(q), [seen[m] for m in w3]
            if st and set(v) <= T20s and goal3(st, v): ok = True; ctrl += not goal3((st[0], st[1], -st[2]), v); break
        assert ok, "stages 2 and 3"
        for m in w3 + w4: g = mul(gam(m), g)
        assert solved(g), "Solved"
        kind = head[0] + " " + route; most[kind] = [max(x, y) for x, y in zip(most.get(kind, [0] * 5), (0, n12, n3, n4, n12 + n3 + n4))]
        most[kind][0] = sum(l.startswith(kind + " ") for l in lines)
    print("SSTM: %d complete solutions, every cube is solved (R random, Z only by good columns, C and E certificates; E: the 56 classes of the review)" % len(lines))
    for kind, m in sorted(most.items()): print("  %-7s %3d positions, most turns in the stages 1 + 2, 3 and 4 and in all: %d %d %d %d" % (kind, *m))
    print("SSTM control: wrong last sign refused %d of %d" % (ctrl, len(lines)))
    assert ctrl == len(lines) == 516 and all(m[1] <= 16 and m[2] <= 15 and m[3] <= 20 and m[4] <= 51 for m in most.values())

def main():
    lines = open(os.path.join(Z, "finish_solutions.txt")).read().splitlines()
    most, ctrl, kinds = [0] * 4, [0, 0], {}
    for line in lines:
        f = line.split("|"); g = start(f)
        w1, w2, w3, w4 = ([parse(s) for s in f[k].split()] if f[k] != "-" else [] for k in (4, 6, 8, 9))
        assert set(w1) <= BTM and set(w2) <= T47 and set(w3) <= T33 and set(w4) <= FACES, "moves"
        for m in w1: g = mul(gam(m), g)
        if f[5] != "-": a, v = parse(f[5][0] + "0123" + f[5][1]); g = mul(gam((a, v)), g)
        assert on_axis(colours(g), 2, 2), "OnAxis after stage 1"
        for m in w2: g = mul(gam(m), g)
        assert at_goal2(g) == 2, "AtGoal2 after stage 2"
        st = ready_state(g); assert st, "Ready"
        assert goal3(st, w3), "Goal3 after stage 3"
        if w3: ctrl[0] += not goal3(st, w3[:-1])
        ctrl[1] += not goal3((st[0], st[1], -st[2]), w3)
        for m in w3 + w4: g = mul(gam(m), g)
        assert solved(g), "Solved"
        most = [max(x, len(w)) for x, w in zip(most, (w1, w2, w3, w4))]; kinds[f[0]] = kinds.get(f[0], 0) + 1
    print("BTM: %d solutions %s: every stage ends where the Lean definitions say, and every cube is solved" % (len(lines), kinds))
    print("most turns in the stages 1, 2, 3 and 4:", *most, "(bounds 7, 8, 14, 20)")
    print("controls refused: last stage 3 move left out %d of %d, wrong last sign %d of %d" % (ctrl[0], len(lines), ctrl[1], len(lines)))
    assert most[0] <= 7 and most[1] <= 8 and most[2] <= 14 and most[3] <= 20 and ctrl == [len(lines)] * 2
if __name__ == "__main__":
    main(); sstm()
