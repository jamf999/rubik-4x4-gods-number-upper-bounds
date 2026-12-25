#!/usr/bin/env python3
"""compounds.py -- every BTM move (one block turn, then any regrip) that merged stage 3 may use, found by trying all of them on 96 stickers.

  python3 -I compounds.py              parts 1-4 (2 s)
  python3 -I compounds.py moves FILE   parts 1, 2 and 5: the state changes printed by "check_moves", recomputed on real sticker cubes

A turn or regrip is a permutation of the 96 sticker places.  The sticker model is ../halfturn47_review/cube.py; it was written separately,
shares nothing with merged_stage3.cpp, and has been compared with every table of up4.h.

The space of merged stage 3, in terms of places: every edge has one wing on the 12 LOW places and one on the 12 HIGH ones; the U/D, L/R and F/B
centre colours are on their own two faces; the B-coloured centres form one of 12 patterns (P12); the matching of the wings is even.
"""
import collections, os, random, sys
sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(here, '..', 'halfturn47_review'))
from cube import *

AXN = ('RL', 'UD', 'FB')
bad = 0
def ok(c, s):
    global bad
    print(('ok    ' if c else 'FAIL  ') + s); bad += not c

def clockwise(face, d):                                    # does the turn d move the centres of this face clockwise, seen from outside?
    s = next(s for s in PLACES if s[1] == face and corners3(s[0]) == 1); q = PLACES[d[AT[s]]]
    a, b = (tuple(x - 3 * n for x, n in zip(p[0], face)) for p in (s, q))
    return sum(x * y for x, y in zip(cross(a, b), face)) < 0
def nm(m):                                                 # usual names; lower case = inner slice, two letters = both slices turned together
    ax, i, j, t = m; names = 'Ll rR'.replace(' ', '') if ax == 0 else 'DduU' if ax == 1 else 'BbfF'; face = ((L, R), (D, U), (B, F))[ax][i >= 2]
    probe = (ax, 3, 3, t) if i >= 2 else (ax, 0, 0, t)     # a slice is named like the outer layer on its side; the sense is that of the layer i
    return names[i:j + 1] + ('2' if t == 2 else '' if clockwise(face, MOVES[probe]) else "'")

FBROT = [M for M in ROTATIONS if img(XR[M], FB) == FB]     # the 8 regrips that keep the F/B axis; they are among the 16 symmetries of the search
def kind(d):
    """What a permutation of the places does to the conditions above.  space: every state of the space goes to a state of the space;
    mirror: the same after exchanging LOW and HIGH or the U/D and L/R roles;  some: only for special wing matchings;  never."""
    w, x = wing_map(d), centre_map(d)
    if img(x, FB) != FB or {img(x, UD), img(x, RL)} != {UD, RL}: return 'never'
    if {img(x, p) for p in P12} != set(P12): return 'some' if any(img(x, p) in P12 for p in P12) else 'never'
    if img(w, LOW) not in (LOW, HIGH): return 'some'
    return 'space' if img(w, LOW) == LOW and img(x, UD) == UD else 'mirror'
def even_stays_even(d):                                    # sign of the turn on the LOW places = sign on the HIGH places
    w = wing_map(d); a, b = sorted(LOW), sorted(HIGH)
    return odd([a.index(w[i]) for i in a]) == odd([b.index(w[i]) for i in b])

def part1():
    print('\n1. All %d block turns with all %d regrips' % (len(MOVES), len(ROTATIONS)))
    K = {m: [kind(then(d, PP[M])) for M in ROTATIONS] for m, d in MOVES.items()}
    always = [m for m in MOVES if 'space' in K[m] or 'mirror' in K[m]]
    some = [m for m in MOVES if m not in always and 'some' in K[m]]
    never = [m for m in MOVES if m not in always and m not in some]
    extra = [m for m in always if m not in H2]
    ok(all(K[m][ROTATIONS.index(ONE)] == 'space' for m in H2), 'all 29 moves of the old move set stay in the space without a regrip')
    ok(len(always) == 33 and len(extra) == 4, '%d block turns keep the whole space after a suitable regrip: the 29 and %s' % (len(always), ', '.join(map(nm, extra))))
    same = True
    for m in always:                                       # the suitable regrips of one turn differ by rotations that keep the F/B axis
        good = [M for M, k in zip(ROTATIONS, K[m]) if k in ('space', 'mirror')]; inv0 = inverse(PP[good[0]])
        same &= {tuple(then(inv0, PP[M])) for M in good} == {tuple(PP[M]) for M in FBROT}
        same &= all(even_stays_even(then(MOVES[m], PP[M])) for M, k in zip(ROTATIONS, K[m]) if k == 'space')
    ok(same, 'each of them with exactly 8 regrips, which differ by the 8 rotations that keep the F/B axis; even matchings stay even')
    print('      only for special wing matchings (%d turns, not used by the search): %s' % (len(some), ' '.join(map(nm, some))))
    print('      never, whatever the regrip (%d turns): %s' % (len(never), ' '.join(map(nm, never))))
    return extra

def part2(extra):
    print('\n2. The new turns are products of two old moves')
    pairs = {tuple(then(MOVES[a], MOVES[b])): (a, b) for a in H2 for b in H2 if a[0] == b[0] and a[1] > b[1] and all(q[1] == q[2] and q[1] in (0, 3) for q in (a, b))}
    old = {tuple(then(MOVES[h], PP[M])) for h in H2 for M in ROTATIONS}
    out = {}
    for m in extra:
        hit = [(M, pairs[tuple(then(MOVES[m], PP[M]))]) for M in ROTATIONS if tuple(then(MOVES[m], PP[M])) in pairs]
        M, (a, b) = hit[0]; out[m] = (M, a, b)
        ok(len(hit) == 1 and det(M) == 1 and M in (turn_matrix(m[0], 1), turn_matrix(m[0], 3)) and M == turn_matrix(m[0], a[3]),
           "%s, then the whole cube turned like %s  =  %s %s, on all 96 stickers; no other regrip does it" % (nm(m), nm(a), nm(a), nm(b)))
        ok(tuple(then(MOVES[a], MOVES[b])) not in old and all(MOVES[m][AT[c]] == AT[c] for c in CORNER_ST), '      not an old move, whatever the regrip; the block turn itself moves no corner')
    return out

def part3(new):
    """Every product of moves on one axis: its price with 29 moves, with 33 moves, and the least number of block turns, regrips being free."""
    print('\n3. All products of moves on one axis: price with 29 moves, with 33 moves, and with any block turns at all')
    vec = lambda m: tuple(m[3] if m[1] <= k <= m[2] else 0 for k in range(4))            # quarter turns of the four layers
    norm = lambda v: min(tuple((c + r) % 4 for c in v) for r in range(4))                # up to turning the whole cube about the axis
    def bfs(gens):
        D = {(0, 0, 0, 0): 0}; q = collections.deque(D)
        while q:
            v = q.popleft()
            for g in gens:
                w = norm(tuple((a + b) % 4 for a, b in zip(v, g)))
                if w not in D: D[w] = D[v] + 1; q.append(w)
        return D
    for ax in range(3):
        o = [vec(m) for m in H2 if m[0] == ax]; A, N, C = bfs(o), bfs(o + [vec(m) for m in new if m[0] == ax]), bfs([vec(m) for m in MOVES if m[0] == ax])
        t = lambda D: ' '.join('%d:%d' % kv for kv in sorted(collections.Counter(D[v] for v in A).items()))
        ok(set(N) == set(A) and all(N[v] == C[v] for v in A), 'axis %s: %d products up to a regrip; none is cheaper with block turns outside the 33.  Number by price: 29 moves  %s;  33 moves  %s;  any  %s'
           % (AXN[ax], len(A), t(A), t(N), t(C)))
        ok(A[norm((2, 0, 0, 2))] == 1, 'axis %s: the two outer half turns together already cost 1 with the old moves (inner double half turn, then a half turn of the cube)' % AXN[ax])

GOALS = {c for p, c in (encode(act(SOLVED, PP[M])) for M in ROTATIONS if encode(act(SOLVED, PP[M]))) if p == tuple(range(12))}
def random_state(rng):
    pi = list(range(12)); rng.shuffle(pi)
    if odd(pi): pi[0], pi[1] = pi[1], pi[0]
    return tuple(pi), rng.randrange(117600)
def part4(new, walks=300, length=40):
    print('\n4. Random walks on real cubes: each compound is played as one block turn and a regrip')
    rng = random.Random(33); used = 0
    for _ in range(walks):
        virt = hand = decode(*random_state(rng), rng); frame = ONE   # hand = the cube on the table, never regripped; virt = the cube as the solver holds it
        for _ in range(length):
            if rng.random() < 0.4: m = rng.choice(list(new)); M, a, b = new[m]; virt = act(act(virt, MOVES[a]), MOVES[b]); used += 1
            else: m = rng.choice(H2); M = ONE; virt = act(virt, MOVES[m])
            back = next(N for N in ROTATIONS if matmul(frame, N) == ONE)
            hand = act(act(act(hand, PP[frame]), MOVES[m]), PP[back]); frame = matmul(M, frame)      # one block turn of the cube on the table
            assert act(hand, PP[frame]) == virt and encode(virt) is not None
    ok(True, '%d walks, %d moves, %d of them compounds: the same 96 stickers after the regrip, always inside the space' % (walks, walks * length, used))
    n = 0
    for _ in range(walks):                                 # every cube at a goal is a solvable 3x3x3, in every frame, before and after a compound
        c = decode(tuple(range(12)), rng.choice(sorted(GOALS)), rng); M, a, b = new[rng.choice(list(new))]
        for k in (c, act(act(c, MOVES[a]), MOVES[b])):
            assert reduced_problem(k) == '' and all(reduced_problem(act(k, PP[N])) == '' for N in rng.sample(ROTATIONS, 3)); n += 1
    ok(True, '%d cubes at the %d goals and one compound further: reduced and solvable as a 3x3x3 in every frame tried' % (n, len(GOALS)))

def part5(path, new):
    """Lines "M ax i j t  state  state" and "C ax t  state  state" (states as 12 numbers and a column) written by check_moves.cpp."""
    print('\n5. The move tables of merged_stage3_btmc.cpp on real cubes'); rng = random.Random(5); n = collections.Counter(); goals = None
    turns = {(m[0], a[3]): (m, M) for m, (M, a, b) in new.items()}; wrong = 0
    for line in open(path):
        f = line.split()
        if f and f[0] == 'G': goals = {int(x) for x in f[1:]}
        if not f or f[0] not in 'MC' or len(f[0]) != 1: continue
        k = 5 if f[0] == 'M' else 3; v = [int(x) for x in f[k:]]; s, o = (tuple(v[:12]), v[12]), (tuple(v[13:25]), v[25])
        cube = decode(s[0], s[1], rng); assert encode(cube) == s
        if f[0] == 'M': cube = act(cube, MOVES[tuple(int(x) for x in f[1:5])])
        else: m, M = turns[int(f[1]), int(f[2])]; cube = act(act(cube, MOVES[m]), PP[M])   # one block turn and the regrip, not two face turns
        wrong += encode(cube) != o; n[' '.join(f[:k])] += 1
    ok(len(n) == 33 and sum(k[0] == 'C' for k in n) == 4 and not wrong, '%d state changes of %d moves (%d of them compounds): %d differ' % (sum(n.values()), len(n), sum(k[0] == 'C' for k in n), wrong))
    ok(goals == GOALS, 'the program starts from the goals of the sticker model: %s' % sorted(GOALS))

if __name__ == '__main__':
    print('sticker model: %d block turns and %d symmetries equal up4.h' % check_up4())
    new = part2(part1())
    if len(sys.argv) > 2 and sys.argv[1] == 'moves': part5(sys.argv[2], new)
    else: part3(new); part4(new)
    print('\nRESULT compounds:', 'all checks passed' if not bad else '%d FAILED' % bad); sys.exit(bad > 0)
