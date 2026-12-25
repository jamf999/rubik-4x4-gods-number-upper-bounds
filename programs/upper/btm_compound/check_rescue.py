#!/usr/bin/env python3
"""check_rescue.py -- replays a random sample of the solutions of rescue.cpp on a 4x4x4 made of 96 coloured stickers.

  python3 -I check_rescue.py prepare CERT N SEED DIR   build the cubes, replay the end of stage 1 and stage 2, write DIR/states.txt
  dist33 solve DIR/states.txt DIR/solved.txt           exact distances and solutions of stage 3 (dist33.cpp, independent of the solver)
  python3 -I check_rescue.py finish DIR                replay stage 3 and judge

CERT is the output of rescue.cpp.  A sample = one line (a position P, one move before the end of stage 1), one of its solutions, and the example
variant that belongs to it.  The rest of the cube is random: which edge each wing pair is, the corners, which wing of a pair is where (as far as the
parities allow).  Only block turns and turns of the whole cube touch the stickers.  The sticker model ../halfturn47_review/cube.py was
written separately from the solver.
Checked for every sample:
  P is not at a goal of stage 1 in any orientation, and the block turn m leads to one;
  stage 2: 9 block turns; the wings called low are one of each pair, an even number of them exchanged; they end on one side of all 12 edges;
  stage 3: dist33 needs at most 13 block turns, and after them the cube is a solvable 3x3x3 with paired edges and finished centres;
  for the 2nd, 3rd .. solution of a line, the earlier ones really lead to a state at distance 14.
"""
import json, os, random, re, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'halfturn47_review'))
import cube as c

ROWS = []                                 # (ax, i, j, t) in the order of BMV
for line in open(os.path.join(HERE, '..', 'up4.h')):
    r = [int(x) for x in re.findall(r'-?\d+', line)] if re.match(r'\{-?\d+,', line) else []
    if len(r) == 76: ROWS.append(tuple(r[:4]))
assert len(ROWS) == 63 and c.check_up4() == (63, 48)
turn = lambda ax, t: c.PP[c.turn_matrix(ax, t)]


class Hands:
    """A cube that counts block turns."""
    def __init__(self, stickers): self.s, self.n = stickers, 0
    def block(self, ax, i, j, t): self.s = c.act(self.s, c.MOVES[ax, i, j, t]); self.n += 1
    def regrip(self, d): self.s = c.act(self.s, d)
    def move(self, k):                    # row of BMV, or 63.. = both outer layers of axis ax turned by t: turn the inner block the other way, regrip
        if k < 63: self.block(*ROWS[k]); return
        ax, t = (k - 63) // 2, 3 if (k - 63) % 2 else 1
        want = c.act(c.act(self.s, c.MOVES[ax, 0, 0, t]), c.MOVES[ax, 3, 3, t])
        self.block(ax, 1, 2, 4 - t); self.regrip(turn(ax, t))
        assert self.s == want


bits = lambda m: [i for i in range(24) if m >> i & 1]
def stage1_goal(s):
    fb = c.colour_mask(s, c.F, c.B)
    return fb == c._bits(c.FB) and frozenset(bits(c.colour_mask(s, c.B))) in c.P12


def build(sample, rng):
    """A random cube for the position P and the variant."""
    C, B0, Q, p, pairs, (D, L, B, b) = (sample[k] for k in ('C', 'B', 'Q', 'p', 'pairs', 'variant'))
    spots = set(range(24)) - set(bits(Q))
    side = set(bits(C)) if D & C == D else spots - set(bits(C))       # the spots of the U/D colours
    assert set(bits(D)) < side and set(bits(L)) < spots - side and (B == B0 or B == Q ^ B0) and B & ~Q == 0
    col = [None] * 24
    for i in range(24):
        if i in side: col[i] = c.D if D >> i & 1 else c.U
        elif i in spots: col[i] = c.L if L >> i & 1 else c.R
        else: col[i] = c.B if B >> i & 1 else c.F
    edge = list(range(12)); rng.shuffle(edge)
    at = [None] * 24
    for j, (x, y) in enumerate(pairs):
        h = [c.LO[edge[j]], c.HI[edge[j]]]
        if rng.random() < .5: h.reverse()
        at[x], at[y] = h
    if c.odd(at) != p:
        x, y = pairs[0]; at[x], at[y] = at[y], at[x]
    assert c.odd(at) == p
    e = c.build(at, col, c.random_corners(rng, c.odd(edge) ^ b))
    assert c.wing_ids(e) == at and not any(stage1_goal(c.act(e, c.PP[M])) for M in c.ROTATIONS)
    return e


def stages12(e, sol):
    """From P: the last move of stage 1, then stage 2.  Returns the start of stage 3."""
    m, r, W, word = sol
    h = Hands(e)
    w = c.wing_ids(e); low = {w[i] for i in bits(W)}                    # home numbers of the wings called low
    assert len(low) == 12 and all((c.MATE[i] in low) != (i in low) for i in range(24)) and sum(i in c.HIGH for i in low) % 2 == 0
    h.block(*ROWS[m]); h.regrip(c.PP[c.SYMMETRIES[r]])
    assert c.det(c.SYMMETRIES[r]) == 1 and stage1_goal(h.s)
    for k in word: h.move(k)
    assert h.n == 1 + len(word) and len(word) == 9
    w = c.wing_ids(h.s)
    assert frozenset(i for i in range(24) if w[i] in low) in (c.LOW, c.HIGH)
    if c.colour_mask(h.s, c.D, c.U) != c._bits(c.UD): h.regrip(turn(2, 1))
    code = c.encode(h.s)
    assert code is not None, 'stage 2 does not end at a goal'
    return h, code


def parse(line):
    head, *sols = line.split('|')
    v = [int(x) for x in head.split()]
    assert len(v) == 29
    out = dict(C=v[1], B=v[2], Q=v[3], p=v[4], pairs=[(v[5 + 2 * i], v[6 + 2 * i]) for i in range(12)], sols=[])
    for s in sols:
        a, w = s.split(':'); a = [int(x) for x in a.split()]
        out['sols'].append((a[:3] + [[int(x) for x in w.split()]], a[3:]))
    return out


if sys.argv[1] == 'prepare':
    cert, n, seed, folder = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    rng = random.Random(seed)
    lines = open(cert).read().splitlines()
    P = [(i, j) for i, l in enumerate(lines) for j in range(l.count('|'))]
    later = [x for x in P if x[1]]        # solutions that were needed because an earlier one led to depth 14
    pick = rng.sample(later, min(len(later), n // 2)); pick += rng.sample(P, min(len(P), n - len(pick)))
    jobs, states = [], []
    for i, j in pick:
        s = parse(lines[i]); s['variant'] = s['sols'][j][1]
        e = build(s, rng)
        for z in range(j + 1):            # the solution, and the earlier ones, which must fail on this variant
            h, (pi, col) = stages12(e, s['sols'][z][0])
            jobs.append(dict(cube=[c.FACES.index(x) for x in h.s], turns=h.n, last=z == j, line=i + 1, sol=z + 1))
            states.append(' '.join(map(str, pi)) + ' %d' % col)
    open(os.path.join(folder, 'states.txt'), 'w').write('\n'.join(states) + '\n')
    json.dump(jobs, open(os.path.join(folder, 'jobs.json'), 'w'))
    print('%d lines with %d solutions, %d of them not the first of their line; %d samples, %d of them later ones; %d replays of 1 + 9 block turns are correct'
          % (len(lines), len(P), len(later), len(pick), sum(1 for x in pick if x[1]), len(jobs)))
else:
    folder = sys.argv[2]
    jobs = json.load(open(os.path.join(folder, 'jobs.json')))
    ans = [[int(x) for x in l.split()] for l in open(os.path.join(folder, 'solved.txt'))]
    assert len(jobs) == len(ans)
    hist, far, longest = {}, 0, 0
    for job, (d, *word) in zip(jobs, ans):
        if not job['last']:
            assert d == 14, 'line %d: solution %d was said to lead to depth 14, not %d' % (job['line'], job['sol'], d); far += 1
            continue
        assert 0 <= d <= 13 and len(word) == d, 'line %d: solution %d leads to depth %d' % (job['line'], job['sol'], d)
        h = Hands([c.FACES[x] for x in job['cube']]); h.n = job['turns']
        for k in word: h.move(k)
        assert c.reduced_problem(h.s) == '' and h.n == 10 + d
        hist[d] = hist.get(d, 0) + 1; longest = max(longest, h.n)
    print('%d samples end at a solvable 3x3x3 with paired edges; stage 3 needs %s; at most %d block turns from P;'
          % (sum(hist.values()), ', '.join('%d moves: %d' % x for x in sorted(hist.items())), longest))
    print('%d replays of earlier solutions of the same line lead to distance 14, as claimed' % far)
