#!/usr/bin/env python3
"""compare.py -- my scan results against the numbers in the authors' logs (../paper_combo/pilot/logs), and against each other."""
import os, re, sys
D = os.environ['CUBE_DATA'] + '/'; O = D + 'sstm51_review/'   # CUBE_DATA: see DATA.md
L = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs/')
RAW = 735471 * 70 * 12870 * 2
theirs = {  # raw states by distance, from the authors' layers.txt / logs
 'z9': [1252584, 5655912, 100265568, 1646397696, 20244529224, 172369135104, 684099723072, 443000737248, 3703951392],
 'p12': [72, 276, 5556, 102072, 1815708, 30910404, 507144528, 7802314464, 93081729960, 577850341752, 635987408448, 9909874560],
 'zeta': [5405304, 10810800, 259456992, 3729699984, 39610553952, 257728811136, 736345129536, 286703396352, 778383744],
 'z10': [3812916, 9963276, 212188680, 3162052872, 34625942904, 240110756688, 732651376224, 313398303744, 997250496]}
bad = 0
for k, v in theirs.items():
    m = [int(l.split()[1]) for l in open(O + 'layers_%s.txt' % k)]
    assert sum(m) == RAW and sum(v) == RAW, k
    ok = m == v; bad += not ok
    print('layers %-4s  %2d distances, sum %d: %s' % (k, len(m), sum(m), 'EQUAL to the authors\' counts' if ok else 'DIFFERENT %s' % m))
def unc(name):
    t = open(L + name + '.log').read()
    a = re.search(r'classes not covered with pair a: (\d+); of these covered by switching to pair b or c: (\d+) \((\d+) raw\)', t)
    u = re.search(r'UNCOVERED: (\d+) classes, (\d+) raw', t)
    return tuple(map(int, a.groups() + u.groups()))
for name, want in (('cover_full', (16010949, 15994984, 3070401024, 15965, 3046080)), ('cover_no10', (None, None, None, 16021, 3056832)), ('cover_no9', (None, None, None, 239932585, 46064035008))):
    g = unc(name); ok = all(w is None or w == x for w, x in zip(want, g)); bad += not ok
    print('%-11s not covered with pair A %d, switched %d (%d raw), UNCOVERED %d classes, %d raw: %s' % ((name,) + g + ('EQUAL' if ok else 'DIFFERENT from %s' % (want,),)))
# The authors' row "without p12" (15,991 classes, 3,051,072 raw) counts only their candidates, the classes with p12 distance > 9 for pair A.  Dropping p12
# leaves more classes; rawcheck splits my list by that distance.
g = unc('cover_nop12'); t = open(L + 'nop12_check.log').read()
m = list(map(int, re.search(r'(\d+) classes: within 9: (\d+) classes, (\d+) raw states;  farther: (\d+) classes, (\d+) raw', t).groups()))
ok = m[0] == g[3] and m[1] + m[3] == g[3] and m[2] + m[4] == g[4] and m[3:] == [15991, 3051072]; bad += not ok
print('cover_nop12 UNCOVERED %d classes, %d raw; %d of them (%d raw) have p12 distance > 9: %s' % (g[3], g[4], m[3], m[4], 'EQUAL to the authors\' row, which counts only these' if ok else 'DIFFERENT'))
print('cover_min   (only p12 within 9 and zg9 within 7): UNCOVERED %d classes, %d raw' % unc('cover_min')[3:])
s = {k: [l.split() for l in open(O + 'layers_%s.txt.sample' % k)] for k in theirs}
for name, rule in (('unc_full', lambda d: d['p12'] <= 9 or d['zeta'] <= 5 or d['z10'] <= 6 or d['z9'] <= 7), ('unc_min', lambda d: d['p12'] <= 9 or d['z9'] <= 7)):
    c = [l.split() for l in open(O + name + '.txt.sample')]
    diff = unc_n = 0
    for i, x in enumerate(c):
        d = {}
        for k in s: assert s[k][i][:4] == x[:4]; d[k] = int(s[k][i][4])
        diff += rule(d) != (x[4] == '1'); unc_n += x[4] == '0'
    bad += diff > 0
    print('%s: coverage of %d random raw states recomputed from the four distances: %d differences (%d states not covered with pair A)' % (name, len(c), diff, unc_n))
# the reach of the depth-9 classes: share of the 2,704,156 wing sets, as multisets, for the authors' covered / bad / undecided classes and for mine
A = {}
for l in open(D + 'pilot_s2z_sstm9/classes_SSTM_ext_all_9.txt'):
    f = l.split(); A.setdefault('covered' if f[7] == 'covered' else 'other', []).append(f[6])
share = {l.split()[0]: '%.6f' % (int(l.split()[1]) / 27041.56) for l in open(O + 'shares9.txt')}
claim = {l.strip() for l in open(O + 'z9_claim.txt')}; rest = {l.split()[0] for l in open(O + 'z9_unclaimed.txt')}
near = lambda x, y: len(x) == len(y) and all(abs(float(u) - float(v)) < 2e-6 for u, v in zip(sorted(x, key=float), sorted(y, key=float)))
ok = near(A['covered'], [share[k] for k in claim]) and near(A['other'], [share[k] for k in rest]); bad += not ok
print('shares within 9 of the %d covered and %d other tested classes: %s; least covered share %s%%' % (len(A['covered']), len(A['other']), 'EQUAL to mine as multisets' if ok else 'DIFFERENT', min((share[k] for k in claim), key=float)))
print('COMPARE', 'PASSED' if not bad else 'FAILED (%d)' % bad)
sys.exit(bad > 0)
