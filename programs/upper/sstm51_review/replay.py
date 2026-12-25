#!/usr/bin/env python3
"""replay.py -- plays the solutions of solve.cpp on a sticker model written here from scratch (no code or table of the C++ programs is used).

usage: replay.py SOLUTIONS [UNCOVERED [corrupt]]     corrupt: one random move of every solution is changed; every line must then be rejected

A line of SOLUTIONS:  kind route n12 n3 n333 a a1 b p | colours of the 96 stickers | moves "axis layer quarter-turns" (three digits each)
Stickers: cubie coordinates 0..3 on x (L to R), y (D to U), z (B to F); direction d = 2*axis + (1 on the positive side); the sticker (c, d) has
number 16*d + 4*c[axis+1] + c[axis+2] (axes mod 3).  Colour e = the direction where this colour is at home.
Move (a, l, t): layer l of axis a turns t quarter turns, right-handed.  One move = one turn of one layer = cost 1 in the slice-turn metric.
Checks, for every line: the moves solve the cube (every face has one colour), so the start is a real position; n12 <= 16, n3 <= 15, n333 <= 20, all moves
counted, total <= 51; after n12 moves the position is a start of merged stage 3 for some axis; the n3 moves are moves of merged stage 3 for that axis and
lead to a 3x3x3 position; the last n333 moves turn outer layers only; the class (a, a1, b, p) is the one of the start position; for kinds C and E the
class is in the list UNCOVERED (up to the symmetries of the cube and the two exchanges of names)."""
import sys, itertools
from collections import Counter

def turnv(v, a, t):                      # v: coordinates -3, -1, 1, 3 or a direction vector
    v = list(v); b, c = (a + 1) % 3, (a + 2) % 3
    for _ in range(t): v[b], v[c] = -v[c], v[b]
    return tuple(v)
def dvec(d): return tuple((1 if d & 1 else -1) if i == d // 2 else 0 for i in range(3))
DIR = {dvec(d): d for d in range(6)}
def num(c, d): a = d // 2; q = [(x + 3) // 2 for x in c]; return 16 * d + 4 * q[(a + 1) % 3] + q[(a + 2) % 3]
CO = (-3, -1, 1, 3)
STK = {}
for c in itertools.product(CO, repeat=3):
    for d in range(6):
        if c[d // 2] == (3 if d & 1 else -3): STK[num(c, d)] = (c, d)
assert len(STK) == 96
MOVE = {}
for a in range(3):
    for l in range(4):
        for t in (1, 2, 3):
            p = list(range(96))
            for s, (c, d) in STK.items():
                if c[a] == CO[l]: p[s] = num(turnv(c, a, t), DIR[turnv(dvec(d), a, t)])
            assert sorted(p) == list(range(96))
            MOVE[(a, l, t)] = p
def play(col, m):
    r = [0] * 96; p = MOVE[m]
    for s in range(96): r[p[s]] = col[s]
    return r
def nout(c): return sum(abs(x) == 3 for x in c)
SPOT = [s for s in range(96) if nout(STK[s][0]) == 1]          # centre spots 0..23 in the order of the sticker numbers
WING = sorted({c for c, d in STK.values() if nout(c) == 2})
ROT = []                                                       # the 24 rotations and the 24 reflections as signed permutations
for pm in itertools.permutations(range(3)):
    for sg in itertools.product((1, -1), repeat=3):
        inv = sum(pm[j] > pm[i] for i in range(3) for j in range(i))
        ROT.append((pm, sg, (-1) ** inv * sg[0] * sg[1] * sg[2]))
def app(g, v): return tuple(g[1][i] * v[g[0][i]] for i in range(3))
WHO = {}                                                       # (place, colours by direction) -> home of the wing
for g in ROT:
    if g[2] != 1: continue
    for h in WING:
        key = (app(g, h), frozenset((DIR[app(g, dvec(d))], d) for d in range(6) if h[d // 2] == (3 if d & 1 else -3)))
        assert key not in WHO; WHO[key] = h
def wings(col): return {p: WHO[(p, frozenset((d, col[num(p, d)]) for d in range(6) if p[d // 2] == (3 if d & 1 else -3)))] for p in WING}
def parity(perm):
    seen, s = set(), 0
    for i in perm:
        n = 0
        while i not in seen: seen.add(i); i = perm[i]; n += 1
        s ^= (n - 1) & 1 if n else 0
    return s
def mate(c): return tuple(x if abs(x) == 3 else -x for x in c)
def h2(m, X): return m[2] == 2 or (m[1] in (0, 3) and m[0] != X)   # moves of merged stage 3 with the special pair on axis X
def orbit(c, X):
    o, q = {c}, [c]
    for v in q:
        for m in MOVE:
            if h2(m, X) and v[m[0]] == CO[m[1]]:
                w = turnv(v, m[0], m[2])
                if w not in o: o.add(w); q.append(w)
    return o
LOWOF = {X: orbit(WING[0], X) for X in range(3)}
def patterns(X):                                               # the 12 patterns of one colour on axis X: orbit of a whole face
    sp = [s for s in SPOT if STK[s][1] // 2 == X]
    st = frozenset(s for s in sp if STK[s][1] == 2 * X); o, q = {st}, [st]
    for v in q:
        for m in MOVE:
            if h2(m, X):
                w = frozenset(MOVE[m][s] for s in v)
                if w not in o: o.add(w); q.append(w)
    return o
PAT = {X: patterns(X) for X in range(3)}
assert all(len(LOWOF[X]) == 12 and len(PAT[X]) == 12 for X in range(3))
def spotsym(g): return [SPOT.index(num(app(g, STK[s][0]), DIR[app(g, dvec(STK[s][1]))])) for s in SPOT]
SYMS = [spotsym(g) for g in ROT]
def img(q, m): return sum(1 << q[i] for i in range(24) if m >> i & 1)
def stage3start(col):
    """the axis X for which this is a start of merged stage 3, or None"""
    w = wings(col)
    if parity(w): return None
    home = {}
    for p, h in w.items(): home[h] = p
    for X in range(3):
        on = [{col[s] // 2 for s in SPOT if STK[s][1] // 2 == A} for A in range(3)]
        if any(len(z) != 1 for z in on): return None
        P = next(iter(on[X]))
        if frozenset(s for s in SPOT if col[s] == 2 * P) not in PAT[X]: continue
        if any((home[h] in LOWOF[X]) == (home[mate(h)] in LOWOF[X]) for h in WING): continue
        names = sum((home[h] in LOWOF[X]) != (h in LOWOF[X]) for h in LOWOF[X])   # edges whose two wings have exchanged their names
        if names % 2 == 0: return X
    return None
def check(line, unc, change=None):
    """raises AssertionError unless the line is right; returns (kind, route, n12, n3, n333, class in the uncovered list or None)"""
    head, colours, moves = line.split('|')
    kind, route, *v = head.split()
    n12, n3, n333, a, a1, b, p = map(int, v)
    start = [int(x) for x in colours.strip()]
    assert len(start) == 96 and all(start.count(e) == 16 for e in range(6))
    ms = [tuple(map(int, m)) for m in moves.split()]
    if change is not None:
        i = change.randrange(len(ms)); ms[i] = change.choice([m for m in MOVE if m != ms[i]])
    assert len(ms) == n12 + n3 + n333 <= 51 and n12 <= 16 and n3 <= 15 and n333 <= 20, "lengths"
    # the class of the start
    ca = [i for i in range(3) if sum(1 << j for j in range(24) if start[SPOT[j]] == 2 * i) == a1]
    assert len(ca) == 1
    P = ca[0]
    pair = lambda i: sum(1 << j for j in range(24) if start[SPOT[j]] // 2 == i)
    assert pair(P) == a and pair((P + 1) % 3) == b and parity(wings(start)) == p, "class"
    hit = None
    if kind in 'CE' and unc is not None:
        for q in SYMS:
            A, A1, B = img(q, a), img(q, a1), img(q, b)
            for x in (A1, A ^ A1):
                for y in (B, 0xffffff ^ A ^ B):
                    if (A, x, y, p) in unc: hit = (A, x, y, p)
        assert hit, "class not in the uncovered list"
    col = start
    for m in ms[:n12]: col = play(col, m)
    X = stage3start(col)
    assert X is not None, "stages 1+2 do not end in a start of merged stage 3"
    for m in ms[n12:n12 + n3]:
        assert h2(m, X), "not a move of merged stage 3"
        col = play(col, m)
    w = wings(col)
    assert all(len({col[s] for s in SPOT if STK[s][1] == d}) == 1 for d in range(6)) and all(w[mate(q)] == mate(w[q]) for q in WING), "not a 3x3x3 position"
    for m in ms[n12 + n3:]:
        assert m[1] in (0, 3), "an inner layer in the 3x3x3 part"
        col = play(col, m)
    assert all(len({col[s] for s in range(96) if STK[s][1] == d}) == 1 for d in range(6)), "not solved"
    return kind, route, n12, n3, n333, hit
def main():
    unc = {tuple(map(int, l.split())) for l in open(sys.argv[2])} if len(sys.argv) > 2 else None
    lines = open(sys.argv[1]).read().splitlines()
    if len(sys.argv) > 3 and sys.argv[3] == 'corrupt':
        import random
        r, rejected = random.Random(1), 0
        for l in lines:
            try: check(l, unc, r)
            except AssertionError: rejected += 1
        print('CORRUPTED: %d of %d changed solutions are rejected' % (rejected, len(lines)))
        sys.exit(rejected != len(lines))
    tot, kinds, cls, longest = Counter(), Counter(), set(), {}
    for l in lines:
        kind, route, n12, n3, n333, hit = check(l, unc)
        tot[n12 + n3 + n333] += 1; kinds[kind + ' ' + route] += 1
        if hit: cls.add(hit)
        m = longest.setdefault(kind + ' ' + route, [0] * 4)
        for i, x in enumerate((n12, n3, n333, n12 + n3 + n333)): m[i] = max(m[i], x)
    print('REPLAY PASSED: %d positions solved on the sticker model; total lengths: %s; different classes from the uncovered list among them: %d' % (len(lines), dict(sorted(tot.items())), len(cls)))
    for k in sorted(kinds): print('  %-8s %4d positions; longest stages 1+2: %d, stage 3: %d, 3x3x3: %d, total: %d' % (k, kinds[k], *longest[k]))
main()
