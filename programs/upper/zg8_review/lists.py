#!/usr/bin/env python3
"""lists.py CLASSFILE COVERED BAD UNDECIDED -- the author's verdicts against the results of prove.cpp, class by class (the author's numbers)."""
import sys
theirs = {}
for l in open(sys.argv[1]):
    f = l.split()
    assert f[0] == 'CLASS' and int(f[1]) not in theirs
    theirs[int(f[1])] = f[7]
mine, k = {}, set()
for fn, want in zip(sys.argv[2:], ('covered', 'bad', 'undecided')):
    n = {0: 0, 1: 0, 2: 0}
    for l in open(fn):
        f = l.split()
        assert theirs[int(f[1])] == want and int(f[1]) not in mine and int(f[0]) not in k
        k.add(int(f[0])); mine[int(f[1])] = int(f[2]); n[int(f[2])] += 1
        assert len(f) == 6 + 12 * (f[2] == '1')
    print('author: %-9s %5d   own search: %5d without a bad pairing, %3d with a bad pairing, %d open' % (want, sum(v == want for v in theirs.values()), n[0], n[1], n[2]))
missing = [x for x in theirs if x not in mine]
assert not missing, '%d classes not searched' % len(missing)
assert all(mine[x] == 0 for x in theirs if theirs[x] == 'covered') and all(mine[x] == 1 for x in theirs if theirs[x] == 'bad')
print('LISTS AGREE: every covered class proved, every bad class has a bad pairing')
