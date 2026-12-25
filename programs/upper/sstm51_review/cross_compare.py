#!/usr/bin/env python3
"""cross_compare.py -- verdicts of cross.cpp (search of the SSTM 52 review on my reach sets) against mine."""
import os
O = os.environ['CUBE_DATA'] + '/sstm51_review/'   # CUBE_DATA: see DATA.md
mine = {}
for f in ('z9_verdicts.txt', 'z9_unclaimed_verdicts.txt'):
    for l in open(O + f): x = l.split(); mine[x[0]] = x[2]
tight = {l.split()[0] for l in open(O + 'tight40.txt')}
v = [l.split() for l in open(O + 'cross_verdicts.txt')]
assert len(v) == 70 and len({x[0] for x in v}) == 70
diff = sum(mine[x[0]] != x[1] for x in v)
g = sum(x[1] == 'good' for x in v); b = sum(x[1] == 'bad' for x in v)
tg = sum(x[1] == 'good' for x in v if x[0] in tight)
print('CROSS: 70 classes decided by the search of the SSTM 52 review on my reach sets: %d good, %d bad; the 40 tightest claimed classes: %d good; verdicts that differ from mine: %d' % (g, b, tg, diff))
print('CROSS', 'PASSED' if diff == 0 and g == 40 and b == 30 and tg == 40 else 'FAILED')
