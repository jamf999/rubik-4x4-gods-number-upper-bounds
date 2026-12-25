#!/usr/bin/env python3
"""count_cases.py -- how many cases must bad12.cpp have?  Burnside's lemma on the sticker model of ../halfturn47_review/cube.py.

  python3 -I count_cases.py        2 s

A case is a choice of the spots Q of the F/B colours, B of colour B and C of the U/D colours, one block turn before a goal of stage 1, up to the 48
symmetries of the cube, the exchange of colour B and F, and the exchange of the U/D and the R/L colours; times 2 for the wing parity.
Nothing of the C++ programs is used.  Also counted: the last moves that lead from each (Q, B) to a goal, up to turns that keep the F/B axis.
"""
import itertools, os, sys
from fractions import Fraction
from math import comb
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'halfturn47_review'))
import cube as c

ALL = frozenset(range(24))
goals = {(c.img(c.XR[M], c.FB), c.img(c.XR[M], p)) for M in c.ROTATIONS for p in c.P12}
before = {(c.img(d, Q), c.img(d, B)) for Q, B in goals for d in c.XM.values()} - goals
print('one colour pair: %d goals of stage 1, %d positions one block turn before them' % (len(goals), len(before)))

frame = [M for M in c.ROTATIONS if c.img(c.XR[M], c.FB) == c.FB]
ends = set()
for Q, B in before:
    kinds = set()
    for m, d in c.XM.items():
        for M in c.ROTATIONS:
            if (c.img(c.XR[M], c.img(d, Q)), c.img(c.XR[M], c.img(d, B))) in goals and c.img(c.XR[M], c.img(d, Q)) == c.FB:
                full = c.then(c.MOVES[m], c.PP[M])
                kinds.add(min(tuple(c.then(full, c.PP[N])) for N in frame))
    ends.add(len(kinds))
print('different endings of each of them, up to the %d turns that keep the F/B axis: %s' % (len(frame), sorted(ends)))

def cycles(d, s):
    out, todo = [], set(s)
    while todo:
        a = todo.pop(); n, b = 1, d[a]
        while b != a: todo.discard(b); n += 1; b = d[b]
        out.append(n)
    return out
def subsets_fixed(lengths, size):                      # unions of cycles with this many elements
    ways = [1] + [0] * size
    for n in lengths:
        for k in range(size, n - 1, -1): ways[k] += ways[k - n]
    return ways[size]
total = 0
for M in c.SYMMETRIES:
    d = c.XR[M]
    for Q, B in before:
        if c.img(d, Q) != Q: continue
        t = (c.img(d, B) == B) + (c.img(d, B) == Q - B)  # without and with the exchange of B and F
        if not t: continue
        L = cycles(d, ALL - Q)
        total += t * (subsets_fixed(L, 8) + (2 ** len(L) if all(n % 2 == 0 for n in L) else 0))
n = Fraction(total, 48 * 2 * 2)
print('%d x %d = %d choices of (Q, B, C) in %s classes; with the wing parity %s cases' % (len(before), comb(16, 8), len(before) * comb(16, 8), n, 2 * n))
