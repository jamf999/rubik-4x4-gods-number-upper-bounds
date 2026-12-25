#!/usr/bin/env python3
"""replay.py -- plays the solutions written by solve.cpp on coloured stickers and checks every claim about them.

Written separately from geom.h: the cube is a dictionary (position, normal) -> colour with 96 entries, and a turn moves the entries.
The only thing taken from the C++ side is the text of the moves and, for placed positions, the coordinates of its place numbers.

Per position:
  1. start: scramble turns from the solved cube, or colours and wings put in place (a wing fits a place in exactly one way);
  2. stage 1': at most 7 block turns; then the 8 stickers of pair A cover two opposite faces;
  3. a turn of the whole cube brings them to F and B;
  4. stage 2: at most 8 moves; each is one block turn that keeps the F/B centres on F/B, or one block turn plus a turn of the whole cube;
  5. the end lies in the start set of merged stage 3 (function `stage3_start`).
Usage: replay.py GEOMETRY FILE ...        replay.py GEOMETRY selftest
"""
import sys, random, itertools
from collections import Counter

C4 = (-3, -1, 1, 3)
def rot(v, ax, t):
    """right-handed quarter turns about the positive axis ax"""
    v = list(v)
    for _ in range(t % 4):
        i, j = (ax + 1) % 3, (ax + 2) % 3
        v[i], v[j] = -v[j], v[i]
    return tuple(v)
STICKERS = [(p, n) for p in itertools.product(C4, repeat=3) for ax in range(3) for s in (-1, 1)
            for n in [tuple(s if k == ax else 0 for k in range(3))] if p[ax] == 3 * s]
assert len(STICKERS) == 96
FACE = {(0, 0, 1): 0, (0, 0, -1): 1, (1, 0, 0): 2, (-1, 0, 0): 3, (0, 1, 0): 4, (0, -1, 0): 5}   # colours: 0/1 pair A, 2/3 pair B, 4/5 pair C
SOLVED = {(p, n): FACE[n] for p, n in STICKERS}

def turn_map(ax, layers, t):
    return {(p, n): ((rot(p, ax, t), rot(n, ax, t)) if (p[ax] + 3) // 2 in layers else (p, n)) for p, n in STICKERS}
MAPS = {}
def play(cube, ax, layers, t):
    key = (ax, layers, t)
    if key not in MAPS:
        MAPS[key] = list(turn_map(*key).items())
    return {b: cube[a] for a, b in MAPS[key]}
ALL4 = (0, 1, 2, 3)
def parse(name):
    """'x12+' = layers 1 and 2 of the x axis by one quarter turn; 'x03+' = both outer layers"""
    ax, t, digits = 'xyz'.index(name[0]), {'+': 1, '2': 2, '-': 3}[name[-1]], tuple(int(c) for c in name[1:-1])
    return ax, digits, t
def block_turn(cube, name):
    ax, d, t = parse(name)
    assert len(d) in (1, 2) and d[-1] - d[0] == len(d) - 1, 'not a block turn: ' + name
    return play(cube, ax, d, t)
def stage2_move(cube, name):
    ax, d, t = parse(name)
    if d == (0, 3):                                   # one block turn of the two middle layers, then the whole cube
        assert ax in (0, 1) and t in (1, 3)
        r = play(play(cube, ax, (1, 2), 4 - t), ax, ALL4, t)
        assert r == play(play(cube, ax, (0,), t), ax, (3,), t), 'compound'
    else:
        r = block_turn(cube, name)
    return r

CENTRE = [(p, n) for p, n in STICKERS if sum(abs(x) == 3 for x in p) == 1]
WING = [p for p in itertools.product(C4, repeat=3) if sum(abs(x) == 3 for x in p) == 2]
CORNER = [p for p in itertools.product(C4, repeat=3) if sum(abs(x) == 3 for x in p) == 3]
assert len(CENTRE) == 24 and len(WING) == 24 and len(CORNER) == 8
def rotations():
    out, seen = [], set()
    for a in range(4):
        for b in range(4):
            for c in range(4):
                f = lambda v, a=a, b=b, c=c: rot(rot(rot(v, 0, a), 1, b), 2, c)
                k = (f((1, 0, 0)), f((0, 1, 0)))
                if k not in seen:
                    seen.add(k); out.append(f)
    return out
ROT = rotations()
assert len(ROT) == 24
# a wing: home place h, place p -> the one rotation that takes h to p
FIT = {}
for h in WING:
    for r in ROT:
        assert (h, r(h)) not in FIT
        FIT[h, r(h)] = r
assert len(FIT) == 576
def normals(p):
    return [tuple((1 if p[k] > 0 else -1) if k == ax else 0 for k in range(3)) for ax in range(3) if abs(p[ax]) == 3]
LOOKS = {}
for h in WING:
    for p in WING:
        r = FIT[h, p]
        look = tuple(sorted((r(n), FACE[n]) for n in normals(h)))
        assert (p, look) not in LOOKS                 # the colours in a place name the wing
        LOOKS[p, look] = h
def wings(cube):
    """home place of the wing in every wing place"""
    return {p: LOOKS[p, tuple(sorted((n, cube[p, n]) for n in normals(p)))] for p in WING}
def parity(perm):
    seen, s = set(), 0
    for a in perm:
        l = 0
        while a not in seen:
            seen.add(a); a = perm[a]; l += 1
        s += max(l - 1, 0)
    return s % 2
def mate(p):
    return tuple(-x if abs(x) == 1 else x for x in p)

# stage 3: half turns of every block, quarter turns of the outer layers L, R, D, U, and both outer layers of x or y together
STAGE3 = [(ax, tuple(range(lo, hi + 1)), 2) for ax in range(3) for lo in range(4) for hi in range(lo, min(3, lo + 1) + 1)]
STAGE3 += [(ax, (l,), t) for ax in (0, 1) for l in (0, 3) for t in (1, 3)]
assert len(STAGE3) == 21 + 8
def orbit(start, act):
    seen, todo = {start}, [start]
    while todo:
        x = todo.pop()
        for g in STAGE3:
            y = act(x, g)
            if y not in seen:
                seen.add(y); todo.append(y)
    return seen
HALF = orbit(WING[0], lambda p, g: rot(p, g[0], g[2]) if (p[g[0]] + 3) // 2 in g[1] else p)      # 12 wing places: one half
OTHER = set(WING) - HALF
assert len(HALF) == 12 and all(mate(p) in OTHER for p in HALF)
F_SPOTS = frozenset(c for c in CENTRE if c[1] == (0, 0, 1))
PATTERNS = orbit(F_SPOTS, lambda S, g: frozenset((rot(p, g[0], g[2]), rot(n, g[0], g[2])) if (p[g[0]] + 3) // 2 in g[1] else (p, n) for p, n in S))
assert len(PATTERNS) == 12
def axis_of(cube, colours):
    """axis whose two faces hold all the centres of these two colours, or None"""
    ax = {next(k for k in range(3) if n[k]) for p, n in CENTRE if cube[p, n] in colours}
    return ax.pop() if len(ax) == 1 else None
def stage3_start(cube):
    """the start set of merged stage 3, read off the stickers; returns '' or the reason why not"""
    if axis_of(cube, (0, 1)) != 2: return 'pair A is not on F/B'
    if frozenset(c for c in CENTRE if cube[c] == 0) not in PATTERNS: return 'pattern of pair A'
    if {axis_of(cube, (2, 3)), axis_of(cube, (4, 5))} != {0, 1}: return 'pairs B and C'
    w = wings(cube)
    flips = 0
    in_half = {w[p] for p in HALF}                    # wings (named by home places) in one half of the places
    for h in HALF:
        if (h in in_half) == (mate(h) in in_half): return 'both wings of an edge in one half'
        flips += h not in in_half
    if flips % 2: return 'odd number of flipped edges'
    if parity(w): return 'odd wing permutation'
    return ''
def pieces_ok(cube):
    """every wing and corner is a real piece, 4 centres of each colour"""
    if sorted(wings(cube).values()) != sorted(WING): return False
    if any(v != 4 for v in Counter(cube[c] for c in CENTRE).values()): return False
    got = set()
    for p in CORNER:
        look = {n: cube[p, n] for n in normals(p)}
        hit = [h for h in CORNER for r in ROT if r(h) == p and all(look[r(n)] == FACE[n] for n in normals(h))]
        if len(hit) != 1: return False
        got.add(hit[0])
    return len(got) == 8

def read_geometry(fn):
    cen, win = {}, {}
    for line in open(fn):
        f = line.split()
        v = tuple(int(x) for x in f[2:])
        if f[0] == 'centre': cen[int(f[1])] = (v[:3], v[3:])
        else: win[int(f[1])] = v
    assert sorted(cen.values()) == sorted(CENTRE) and sorted(win.values()) == sorted(WING)
    return cen, win
def place(cen, win, col, pos):
    cube = dict(SOLVED)
    for i, c in enumerate(col): cube[cen[i]] = c
    for i, j in enumerate(pos):
        h, p = win[i], win[j]
        r = FIT[h, p]
        for n in normals(h): cube[p, r(n)] = FACE[n]
    return cube
def check(line, cen, win):
    kind, scr, col, pos, s1, turn, s2, info = line.rstrip('\n').split('|')
    cube = SOLVED
    if scr != '-':
        for m in scr.split(): cube = block_turn(cube, m)
    else:
        cube = place(cen, win, [int(x) for x in col.split()], [int(x) for x in pos.split()])
    assert pieces_ok(cube), 'not a cube'
    s1 = [] if s1 == '-' else s1.split()
    s2 = [] if s2 == '-' else s2.split()
    assert len(s1) <= 7 and len(s2) <= 8
    for m in s1: cube = block_turn(cube, m)
    assert axis_of(cube, (0, 1)) is not None, "stage 1' does not end with pair A on an axis"
    if turn != '-': cube = play(cube, 'XYZ'.index(turn[0]), ALL4, {'+': 1, '-': 3}[turn[1]])
    assert axis_of(cube, (0, 1)) == 2, 'pair A is not on F/B after the turn of the cube'
    for m in s2:
        cube = stage2_move(cube, m)
        assert axis_of(cube, (0, 1)) == 2, 'a stage 2 move takes pair A off F/B'
    why = stage3_start(cube)
    assert not why, why
    assert pieces_ok(cube)
    d1, d2, w8 = (int(x) for x in info.split())
    assert d1 == len(s1) and d2 == len(s2)
    return len(s1), len(s2)
def selftest(cen, win):
    rnd = random.Random(5)
    ends = Counter()
    # closed under the 33 stage 3 moves, and not under others
    for _ in range(300):
        cube = SOLVED
        for _ in range(30): cube = play(cube, *rnd.choice(STAGE3))
        assert stage3_start(cube) == '' and pieces_ok(cube)
        for ax, layers, t in ((0, (1,), 1), (1, (2,), 3), (2, (0,), 1), (2, (0, 1), 3), (0, (0, 1), 1)):
            ends[stage3_start(play(cube, ax, layers, t)) or 'START SET'] += 1
        # one edge flipped, two wings exchanged, one pair of centres exchanged: must be refused
        col = [cube[cen[i]] for i in range(24)]
        inv = {h: p for p, h in wings(cube).items()}
        pos = [[k for k in range(24) if win[k] == inv[win[i]]][0] for i in range(24)]
        again = place(cen, win, col, pos)             # the same centres and wings put in place: same stickers (corners apart)
        assert all(again[k] == cube[k] for k in STICKERS if k[0] not in CORNER) and stage3_start(again) == ''
        a, b = rnd.sample(range(12), 2)
        q = pos[:]; m = [k for k in range(24) if win[k] == mate(win[a])][0]
        q[a], q[m] = q[m], q[a]
        assert stage3_start(place(cen, win, col, q)) == 'odd number of flipped edges'
        q = pos[:]; q[a], q[b] = q[b], q[a]
        assert stage3_start(place(cen, win, col, q)) in ('odd wing permutation', 'both wings of an edge in one half')
        q = col[:]; i = rnd.choice([k for k in range(24) if q[k] < 2]); j = rnd.choice([k for k in range(24) if q[k] > 1]); q[i], q[j] = q[j], q[i]
        assert stage3_start(place(cen, win, q, pos)) == 'pair A is not on F/B'
    print('self-test: 300 random stage 3 positions accepted; after one foreign turn:', dict(ends))
    # the stage 2 moves are exactly the block turns that keep F/B, plus the 4 compounds
    keep = [(ax, d, t) for ax in range(3) for lo in range(4) for d in [(lo,), (lo, lo + 1)] if d[-1] < 4 for t in (1, 2, 3)
            if axis_of(play(SOLVED, ax, d, t), (0, 1)) == 2]
    print('block turns that keep the F/B centres on F/B: %d, with the 4 compounds %d' % (len(keep), len(keep) + 4))
    assert len(keep) == 43
if __name__ == '__main__':
    cen, win = read_geometry(sys.argv[1])
    if sys.argv[2] == 'selftest':
        selftest(cen, win)
    for fn in sys.argv[2:]:
        if fn == 'selftest': continue
        n, tot, lines = 0, Counter(), [l for l in open(fn)]
        for l in lines:
            tot[check(l, cen, win)] += 1
            n += 1
        # negative tests.  (1) The solutions are shortest over all legal labellings, so without its last move every one of them must be refused.
        short = 0
        for l in lines:
            f = l.split('|'); m = f[6].split()
            if f[6] == '-': continue
            f[6] = ' '.join(m[:-1]) or '-'
            d = f[7].split(); f[7] = '%s %d %s' % (d[0], len(m) - 1, d[2])
            try: check('|'.join(f), cen, win)
            except AssertionError as e: assert str(e), 'refused for a wrong reason'; short += 1
            else: raise SystemExit('a solution without its last move is accepted')
        # (2) One move changed.  Not all of these ends are wrong: X+ and X- differ by the half turn X2, a stage 3 move.  Only counted.
        bad, passed, rnd = 0, 0, random.Random(1)
        for l in lines[:300]:
            f = l.split('|'); m = f[6].split()
            if f[6] == '-': continue
            k = rnd.randrange(len(m)); m[k] = m[k][:-1] + {'+': '-', '-': '+', '2': '+'}[m[k][-1]]
            f[6] = ' '.join(m)
            try: check('|'.join(f), cen, win); passed += 1
            except AssertionError: bad += 1
        by = Counter()
        for (a, b), c in tot.items(): by[a + b] += c
        print('%s: %d positions replayed on stickers, all end in the stage 3 start set; most turns: %d in stage 1\', %d in stage 2, %d together; last move left out: all %d refused; one move changed: %d refused, %d not'
              % (fn.split('/')[-1], n, max(a for a, b in tot), max(b for a, b in tot), max(by), short, bad, passed))
