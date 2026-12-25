#!/usr/bin/env python3
"""finish_grid.py -- follow-up to the review: a third cube, 6 faces of 4 x 4 fields, that uses neither replay.py nor geom.h.
For every scrambled position of finish_plain.txt: solved cube, scramble, then the plain list of block turns (no turn of the whole cube in it) must give the solved cube.
Positions that were put in place have no scramble and are left to finish_replay.py.
Usage: finish_grid.py finish_plain.txt
"""
import sys, random
N = 4
# faces as grids seen from outside; a clockwise turn of one layer of one face, written out by hand for U, and moved to other faces by turning the whole cube
def rotcw(g): return [[g[N-1-c][r] for c in range(N)] for r in range(N)]
def rotccw(g): return rotcw(rotcw(rotcw(g)))
def rot2(g): return rotcw(rotcw(g))
def new(): return {f: [[f]*N for _ in range(N)] for f in 'UDLRFB'}
def layerU(c, k):
    """row k below the top turns clockwise seen from above; k = 0 also turns U, k = 3 also D"""
    c = dict(c)
    F, L, B, R = c['F'][k], c['L'][k], c['B'][k], c['R'][k]
    for f, row in (('L', F), ('B', L), ('R', B), ('F', R)):
        g = [r[:] for r in c[f]]; g[k] = row[:]; c[f] = g
    if k == 0: c['U'] = rotcw(c['U'])
    if k == N-1: c['D'] = rotccw(c['D'])
    return c
def cubeX(c):
    """whole cube turned like R: F to U, U to B, B to D, D to F"""
    return {'U': c['F'], 'F': c['D'], 'D': rot2(c['B']), 'B': rot2(c['U']), 'R': rotcw(c['R']), 'L': rotccw(c['L'])}
def cubeY(c):
    """whole cube turned like U: F to L, L to B, B to R, R to F"""
    return {'U': rotcw(c['U']), 'D': rotccw(c['D']), 'L': c['F'], 'B': c['L'], 'R': c['B'], 'F': c['R']}
def times(f, n, c):
    for _ in range(n): c = f(c)
    return c
def cubeZ(c):  # like F: y back brings F to R, then x, then y
    return cubeY(cubeX(times(cubeY, 3, c)))
def turn(c, ax, layer, t):
    """layer 0..3 from the negative side of the axis, t quarter turns right-handed about the positive axis (= anticlockwise seen from the positive side)"""
    cw = (4 - t) % 4
    # bring the positive end of the axis to U, turn row 3 - layer, and go back
    if ax == 1: go, back = (lambda c: c), (lambda c: c)
    elif ax == 2: go, back = cubeX, lambda c: times(cubeX, 3, c)                    # F to U
    else: go, back = (lambda c: times(cubeZ, 3, c)), cubeZ                          # R to U = z anticlockwise
    c = go(c)
    for _ in range(cw): c = layerU(c, N-1-layer)
    return back(c)
def play(c, m):
    ax, t = 'xyz'.index(m[0]), {'+': 1, '2': 2, '-': 3}[m[-1]]
    d = [int(x) for x in m[1:-1]]
    assert len(d) == 1 or (len(d) == 2 and d[1] == d[0] + 1), m
    for l in d: c = turn(c, ax, l, t)
    return c
def solved(c): return all(len({x for r in g for x in r}) == 1 for g in c.values())
# where the faces go: R takes F to U, U takes F to L, F takes U to R (clockwise seen from the turned face)
c = new()
one = lambda g: {x for r in g for x in r}
assert [one(cubeX(c)[f]) for f in 'UBDF'] == [{'F'}, {'U'}, {'B'}, {'D'}] and [one(cubeY(c)[f]) for f in 'LBRF'] == [{'F'}, {'L'}, {'B'}, {'R'}]
assert [one(cubeZ(c)[f]) for f in 'RDLU'] == [{'U'}, {'R'}, {'D'}, {'L'}]
# single turns in the notation x3- = R, y3- = U, z3- = F, x0+ = L, y0+ = D, z0+ = B: which face sends stickers where
col = lambda g, k: [r[k] for r in g]
assert col(play(c, 'x3-')['U'], 3) == ['F'] * 4 and play(c, 'y3-')['L'][0] == ['F'] * 4 and col(play(c, 'z3-')['R'], 0) == ['U'] * 4
assert col(play(c, 'x0+')['F'], 0) == ['U'] * 4 and play(c, 'y0+')['R'][3] == ['F'] * 4 and col(play(c, 'z0+')['L'], 0) == ['U'] * 4
for m, f in (('x3-', 'R'), ('y3-', 'U'), ('z3-', 'F'), ('x0+', 'L'), ('y0+', 'D'), ('z0+', 'B')):
    d = new(); d[f] = [[4 * i + j for j in range(4)] for i in range(4)]
    assert play(d, m)[f] == rotcw(d[f])                    # clockwise seen from its own side
# the grid cube is a cube: orders of moves and the usual identities
for _ in range(40): c = play(c, random.choice('xyz') + random.choice(['0','1','2','3','01','12','23']) + random.choice('+2-'))
assert times(cubeX, 4, c) == c and times(cubeY, 4, c) == c and times(cubeZ, 4, c) == c
for a in 'xyz':
    assert play(play(c, a + '0+'), a + '0-') == c and play(play(play(play(c, a+'12+'), a+'12+'), a+'12+'), a+'12+') == c
d, order = play(play(c, 'x3-'), 'y3-'), 1
while d != c: d, order = play(play(d, 'x3-'), 'y3-'), order + 1
assert order == 420      # R U: 105 on the 3x3x3, and the four centres of a face come back after 4
e = c
for _ in range(6): e = play(play(play(play(e, 'x3-'), 'y3-'), 'x3+'), 'y3+')   # (R U R' U')^6
assert e == c
n = bad = 0
tot = 0
for l in open(sys.argv[1]):
    kind, scr, col, pos, lens, mv = l.rstrip('\n').split('|')
    if scr == '-': continue
    c = new()
    for m in scr.split(): c = play(c, m)
    assert not solved(c)
    for m in mv.split(): c = play(c, m)
    assert solved(c), l
    assert len(mv.split()) == sum(map(int, lens.split()))
    n += 1; tot += len(mv.split())
print('grid cube: %d scrambled positions, scramble + plain list of block turns = solved, %d block turns' % (n, tot))
