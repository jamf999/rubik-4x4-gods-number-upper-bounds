#!/usr/bin/env python3
"""Compares my list of bad positions with the author's, exactly.   usage: compare_bad.py AUTHOR.txt.gz MINE_0.txt MINE_1.txt ...
A position = (C, B, Q, p, set of 12 pairs); the order of the pairs and inside the pairs does not matter."""
import collections, gzip, sys


def read(name):
    op = gzip.open if name.endswith('.gz') else open
    with op(name, 'rt') as f:
        for line in f:
            v = list(map(int, line.split()))
            assert len(v) == 29, line
            pairs = sorted(tuple(sorted(v[i:i + 2])) for i in range(5, 29, 2))
            assert sorted(x for q in pairs for x in q) == list(range(24)), line
            yield v[0], (v[1], v[2], v[3], v[4], tuple(pairs))


def load(names):
    number, count, s = {}, collections.Counter(), set()
    lines = 0
    for n in names:
        for k, pos in read(n):
            lines += 1
            assert number.setdefault(pos[:4], k) == k
            count[k] += 1
            s.add(pos)
    return number, count, s, lines


an, ac, a, al = load(sys.argv[1:2])
mn, mc, m, ml = load(sys.argv[2:])
print(f"author: {al} lines, {len(a)} different positions in {len(ac)} cases")
print(f"mine:   {ml} lines, {len(m)} different positions in {len(mc)} cases")
print("case numbers with bad positions:", "equal" if an == mn else "DIFFERENT", "; counts per case:", "equal" if ac == mc else "DIFFERENT")
print("  ", ", ".join(f"{k}:{v}" for k, v in mc.most_common()))
print(f"only in the author's list: {len(a - m)};  only in mine: {len(m - a)}")
for x in sorted(m - a)[:5]:
    print("   missed by the author:", x)
for x in sorted(a - m)[:5]:
    print("   missed by me:", x)
print("RESULT compare:", "the two lists are the same set" if a == m and al == len(a) and ml == len(m) else "THE LISTS DIFFER")
