#!/usr/bin/env python3
"""finish_replay.py -- follow-up to the review: plays whole solutions (output of finish.cpp) on coloured stickers, from the start position to the solved cube.

Uses the unchanged replay.py as the cube; takes nothing from the C++ side but the text of the moves and the coordinates of the place numbers.
Per position:
  1. stages 1' and 2: `check` of replay.py (at most 7 + 8, the end is a start of merged stage 3);
  2. stage 3: only its 33 moves, at most 14.  The cube stays in the start set after every move.  At the end every face has one colour and the wings of every edge match;
  3. 3x3x3: only single outer layers;
  4. at the end the cube is the solved cube seen after one of the 24 turns of the whole cube.
Every compound (both outer layers of x or y) is played as ONE turn of the two middle layers and one turn of the whole cube (`stage2_move`).
Second reading, without any turn of the whole cube: all moves are rewritten into the frame of the start position.  This gives one plain list of block turns, each of one layer or
two adjacent layers.  Played alone it must bring every face to one colour, and its length must be the sum of the stages: that is the BTM length.
Usage: finish_replay.py GEOMETRY OUT [PLAIN]       PLAIN: file for the plain lists
"""
import sys
from collections import Counter
import replay as R

FACES = {n: [c for c in R.STICKERS if c[1] == n] for n in R.FACE}
TURNED = [{(r(p), r(n)): c for (p, n), c in R.SOLVED.items()} for r in R.ROT]        # the solved cube in 24 positions
assert len({tuple(t[k] for k in R.STICKERS) for t in TURNED}) == 24
def one_colour(cube): return all(len({cube[k] for k in f}) == 1 for f in FACES.values())
def solved(cube): return cube in TURNED
MOVES3 = {(ax, tuple(d), t) for ax, d, t in R.STAGE3} | {(ax, (0, 3), t) for ax in (0, 1) for t in (1, 3)}
assert len(MOVES3) == 33
def start(f, cen, win):
    if f[1] != '-':
        cube = R.SOLVED
        for m in f[1].split(): cube = R.block_turn(cube, m)
        return cube
    return R.place(cen, win, [int(x) for x in f[2].split()], [int(x) for x in f[3].split()])
def words(s): return [] if s == '-' else s.split()
def unit(ax, s=1): return tuple(s if k == ax else 0 for k in range(3))

class Plain:
    """collects the plain block turns.  back = where the axes of the present frame lie in the frame of the start position"""
    def __init__(self): self.back, self.moves = [unit(0), unit(1), unit(2)], []
    def block(self, ax, d, t):
        v = self.back[ax]
        k = next(i for i in range(3) if v[i])
        if v[k] < 0: d, t = tuple(sorted(3 - l for l in d)), (4 - t) % 4
        assert len(d) in (1, 2) and d[-1] - d[0] == len(d) - 1 and t in (1, 2, 3), 'not a block turn'
        self.moves.append((k, d, t))
    def whole(self, ax, t):
        # the whole cube turns by t about ax: what now lies on axis j came from rot^-1(j)
        new = []
        for j in range(3):
            w = R.rot(unit(j), ax, (4 - t) % 4)
            i = next(i for i in range(3) if w[i])
            new.append(tuple(w[i] * x for x in self.back[i]))
        self.back = new

def finish(line, cen, win):
    """plays one line; returns lengths of the four stages, compounds in stages 2 and 3, the plain list.  Any violation raises AssertionError"""
    f = line.rstrip('\n').split('|')
    assert len(f) == 11, 'a line has 11 fields'
    d1, d2 = R.check('|'.join(f[:8]), cen, win)
    first = cube = start(f, cen, win)
    pl, comp = Plain(), [0, 0]
    def single(m):
        nonlocal cube
        cube = R.block_turn(cube, m); pl.block(*R.parse(m))
    def maybe_compound(m, k):
        nonlocal cube
        ax, d, t = R.parse(m)
        if d != (0, 3): return single(m)
        turned = R.play(R.play(cube, ax, (1, 2), 4 - t), ax, R.ALL4, t)              # one block turn, then the whole cube
        cube = R.stage2_move(cube, m)                                               # the same, compared there with both outer layers turned
        assert cube == turned, 'compound'
        pl.block(ax, (1, 2), 4 - t); pl.whole(ax, t); comp[k] += 1
    for m in words(f[4]): single(m)
    if f[5] != '-':
        ax, t = 'XYZ'.index(f[5][0]), {'+': 1, '-': 3}[f[5][1]]
        cube = R.play(cube, ax, R.ALL4, t); pl.whole(ax, t)
    for m in words(f[6]): maybe_compound(m, 0)
    assert R.stage3_start(cube) == '', 'not a start of stage 3'
    s3, s4 = words(f[8]), words(f[9])
    assert len(s3) <= 14, 'stage 3 is longer than 14'
    for m in s3:
        assert R.parse(m) in MOVES3, 'not a stage 3 move: ' + m
        maybe_compound(m, 1)
        assert R.stage3_start(cube) == '', 'a stage 3 move leaves the start set'
    for n in FACES: assert len({cube[c] for c in R.CENTRE if c[1] == n}) == 1, 'centres after stage 3'
    w = R.wings(cube)
    assert all(w[R.mate(p)] == R.mate(w[p]) for p in R.WING), 'wings are not paired after stage 3'
    for m in s4:
        ax, d, t = R.parse(m)
        assert d in ((0,), (3,)), 'not an outer turn: ' + m
        single(m)
    assert solved(cube) and one_colour(cube), 'NOT SOLVED'
    again = first
    for ax, d, t in pl.moves: again = R.play(again, ax, d, t)
    assert one_colour(again) and solved(again), 'the plain list does not solve the cube'
    n = (d1, d2, len(s3), len(s4))
    assert len(pl.moves) == sum(n) and [int(x) for x in f[10].split()[:2]] == [len(s3), len(s4)], 'lengths'
    return n, comp, pl.moves, first
def refusals(lines, cen, win):
    """breaks the rules on purpose.  In the first six cases the cube still ends solved, so only the rule itself can refuse the line."""
    got = Counter()
    def must(line, *why):
        try: finish(line, cen, win)
        except AssertionError as e:
            assert not why or str(e).startswith(why), 'refused for another reason: %s' % e
            got[str(e).split(':')[0]] += 1
        else: raise SystemExit('a line against the rules is accepted')
    for l in lines:
        f = l.split('|')
        def put(k, v): return '|'.join(f[:k] + [v] + f[k + 1:])
        three, four = f[8].split(), f[9].split()
        if len(three) <= 12: must(put(8, ' '.join(['x1+', 'x1-'] + three)), 'not a stage 3 move')      # an inner quarter turn and back
        must(put(8, ' '.join(three + ['y12', 'y12'] * ((16 - len(three)) // 2))), 'stage 3 is longer than 14')
        must(put(9, ' '.join(four + ['z22', 'z22'])), 'not an outer turn')               # an inner half turn, twice
        must(put(9, ' '.join(four + ['x03+', 'x03-'])), 'not an outer turn')             # a compound counts as an inner turn here
        must(put(9, ' '.join(four + ['y232', 'y232'])), 'not an outer turn')
        must(put(10, '%d %d 0 0' % (len(three), len(four) - 1)), 'lengths')
        must(put(8, ' '.join(three[:-1])), 'centres after stage 3', 'wings are not paired', 'NOT SOLVED')
        if f[3] != '-':                                                                  # two wings of the start exchanged
            p = f[3].split(); p[0], p[1] = p[1], p[0]
            must(put(3, ' '.join(p)))
    return got
def name(m): return 'xyz'[m[0]] + ''.join(map(str, m[1])) + ' +2-'[m[2]]

if __name__ == '__main__':
    cen, win = R.read_geometry(sys.argv[1])
    lines = open(sys.argv[2]).read().splitlines()
    tot, kinds, most, comps, open_, plain, longest = Counter(), {}, [0] * 4, [0, 0, 0], [], [], []
    left_out = changed = 0
    by_stage = [Counter() for _ in range(4)]
    for l in lines:
        f = l.split('|')
        if f[8].startswith('unsolved'):
            open_.append(l); continue
        n, comp, pm, first = finish(l, cen, win)
        k = kinds.setdefault(f[0], [Counter(), [0] * 4])
        k[0][sum(n)] += 1; tot[sum(n)] += 1
        for i in range(4):
            k[1][i] = max(k[1][i], n[i]); most[i] = max(most[i], n[i]); by_stage[i][n[i]] += 1
        comps[0] += comp[0]; comps[1] += comp[1]; comps[2] += sum(comp) > 0
        plain.append((f[0], n, pm, '|'.join(f[1:4])))
        # negative tests on the plain list.  One move left out, or turned by another amount, differs from the solution by a turn of a block: it must never solve the cube.
        fore = [first]
        for m in pm: fore.append(R.play(fore[-1], *m))
        for i in range(len(pm)):
            ax, d, t = pm[i]
            for u in [0] + [u for u in (1, 2, 3) if u != t]:
                cube = R.play(fore[i], ax, d, u) if u else fore[i]
                for m in pm[i + 1:]: cube = R.play(cube, *m)
                assert not one_colour(cube), 'a spoilt solution is accepted'
                if u: changed += 1
                else: left_out += 1
    print('%s: %d positions, %d solved to the end on stickers, %d left open in stage 3' % (sys.argv[2].split('/')[-1], len(lines), len(plain), len(open_)))
    for l in open_: print('  OPEN:', l)
    print("  most turns: stage 1' %d, stage 2 %d, stage 3 %d, 3x3x3 %d; longest solution %d" % (*most, max(tot)))
    for nm, c in zip(("stage 1'", 'stage 2', 'stage 3', '3x3x3', 'total'), by_stage + [tot]):
        print('  %-8s ' % nm + ', '.join('%d: %d' % x for x in sorted(c.items())) + '   (mean %.2f)' % (sum(a * b for a, b in c.items()) / sum(c.values())))
    for k, (c, m) in kinds.items():
        print("  %-7s %3d positions, most per stage %d / %d / %d / %d, totals %d to %d" % (k, sum(c.values()), *m, min(c), max(c)))
    print('  compounds: %d in stage 2, %d in stage 3, in %d of the solutions; each played as one turn of the two middle layers and one turn of the whole cube' % tuple(comps))
    print('  plain lists of block turns, without any turn of the whole cube: all %d solve their position; %d block turns together' % (len(plain), sum(len(p[2]) for p in plain)))
    got = refusals([l for l in lines if not l.split('|')[8].startswith('unsolved')][:60], cen, win)
    print('  lines against the rules: all %d refused (%s)' % (sum(got.values()), ', '.join('%s %d' % x for x in got.most_common())))
    print('  spoilt solutions: %d with one move left out, %d with one move turned by another amount: none solves the cube' % (left_out, changed))
    if len(sys.argv) > 3:
        with open(sys.argv[3], 'w') as o:
            for kind, n, pm, s in plain: o.write('%s|%s|%d %d %d %d|%s\n' % (kind, s, *n, ' '.join(name(m) for m in pm)))
