#!/usr/bin/env python3
"""Broken certificates have to be refused.   usage: negative.py CERT_BINARY CERT.txt GROUPS.key GROUPS.bits WORKDIR
Takes 40 positions with one solution and 40 with several, spoils one thing at a time and runs "cert prep" and "cert union" on the result."""
import os, subprocess, sys

binary, cert, keys, bits, work = sys.argv[1:]
one, more = [], []
with open(cert) as f:
    for line in f:
        (one if line.count('|') == 1 else more).append(line.rstrip('\n'))
        if len(one) >= 40 and len(more) >= 40:
            break
good = one[:40] + more[:40]


def run(mode, lines, positions):
    c, b = os.path.join(work, 'neg_cert.txt'), os.path.join(work, 'neg_bad.txt')
    with open(c, 'w') as f:
        f.write('\n'.join(lines) + '\n')
    with open(b, 'w') as f:
        f.write('\n'.join(x.split('|')[0] for x in positions) + '\n')
    args = [binary, 'prep', c, os.path.join(work, 'neg.key'), b] if mode == 'prep' else [binary, 'union', c, keys, bits]
    r = subprocess.run(args, capture_output=True, text=True)
    return r.returncode, r.stdout.strip().split('\n')[-1]


def spoil(line, f):
    head, sol = line.split('|')[0], line.split('|')[1:]
    v = sol[0].split(':')
    a, w = v[0].split(), v[1].split()
    f(a, w)
    return '|'.join([head, ' ' + ' '.join(a) + ' : ' + ' '.join(w) + ' '] + sol[1:])


def other_move(a, w): w[4] = str((int(w[4]) + 1) % 67)
def two_swapped(a, w): w[0], w[8] = w[8], w[0]
def last_of_stage1(a, w): a[0] = str((int(a[0]) + 1) % 63)
def turn_of_cube(a, w): a[1] = '0' if a[1] != '0' else '24'


def label(line):  # exchanges low and high for one pair: not legal any more
    p = list(map(int, line.split('|')[0].split()))[5:7]
    def f(a, w): a[2] = str(int(a[2]) ^ (1 << p[0]) ^ (1 << p[1]))
    return spoil(line, f)


def pairing(line):  # two pairs exchange partners: another position
    h, rest = line.split('|', 1)
    v = h.split()
    v[6], v[8] = v[8], v[6]
    return ' '.join(v) + ' |' + rest


code, last = run('prep', good, good)
assert code == 0, last
print('unspoiled:', last)
tests = {
    'one move of stage 2 changed': [spoil(x, other_move) for x in good[:1]] + good[1:],
    'two moves of stage 2 exchanged': [spoil(x, two_swapped) for x in good[:1]] + good[1:],
    'last move of stage 1 changed': [spoil(x, last_of_stage1) for x in good[:1]] + good[1:],
    'another turn of the cube': [spoil(x, turn_of_cube) for x in good[:1]] + good[1:],
    'one pair with exchanged labels': [label(good[0])] + good[1:],
    'another pairing': [pairing(good[0])] + good[1:],
    'a position left out': good[1:],
}
wrong = 0
for name, lines in tests.items():
    code, last = run('prep', lines, good)
    print(f"{'refused ' if code else 'ACCEPTED'}  {name}: {last}")
    wrong += code == 0
# the pairing changed in both lists: now the solution itself is wrong or leads elsewhere
code, last = run('union', good, good)
print('unspoiled:', last)
wrong += code != 0
cut = [('|'.join(x.split('|')[:2])) for x in more[:40]]
code, last = run('union', cut, good)
print(f"{'refused ' if code else 'ACCEPTED'}  only the first solution of 40 positions that need more: {last}")
wrong += code == 0 or ' 40 with a variant' not in last
print('RESULT negative:', 'everything spoiled was refused' if not wrong else f'{wrong} WRONG')
sys.exit(wrong != 0)
