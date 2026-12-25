#!/usr/bin/env python3
"""Own 4x4x4 geometry, from integer rotation matrices only.  Writes geo.h (used by all C++ programs here) and compares it
with ../up4.h.  Then checks the finite facts the two claims rest on (python3 geo.py; log in logs/geo.log).

A sticker is (p, n): p in {-3,-1,1,3}^3 the place of its cubie, n the outward unit normal.  A block turn (ax,i,j,t) turns the
stickers of layers i..j (layer k has coordinate 2k-3 on axis ax) by t quarter turns.  Rotations are 3x3 integer matrices of det 1."""
import itertools, re, sys
AX = range(3); LAY = [-3, -1, 1, 3]
def mat(ax, t):
    """t quarter turns about axis ax: e_u -> e_v, e_v -> -e_u, where (ax,u,v) is a cyclic order"""
    u, v = (ax + 1) % 3, (ax + 2) % 3
    M = [[int(r == c) for c in AX] for r in AX]
    Q = [[0] * 3 for _ in AX]; Q[ax][ax] = 1; Q[v][u] = 1; Q[u][v] = -1
    for _ in range(t % 4): M = mul(Q, M)
    return M
def mul(A, B): return [[sum(A[r][k] * B[k][c] for k in AX) for c in AX] for r in AX]
def ap(M, v): return tuple(sum(M[r][c] * v[c] for c in AX) for r in AX)
def det(M): return sum(M[0][k] * (M[1][(k + 1) % 3] * M[2][(k + 2) % 3] - M[1][(k + 2) % 3] * M[2][(k + 1) % 3]) for k in AX)
STICK = [(p, tuple(s if k == a else 0 for k in AX)) for p in itertools.product(LAY, repeat=3) for a in AX for s in (-1, 1) if p[a] == 3 * s]
assert len(STICK) == 96
axis = lambda n: next(k for k in AX if n[k])
kind = lambda p: sum(abs(c) == 3 for c in p)                    # 3 corner, 2 wing, 1 centre
order = lambda s: (axis(s[1]), sum(s[1]), [s[0][k] for k in AX if k != axis(s[1])])
CORN = sorted((s for s in STICK if kind(s[0]) == 3), key=order); CENT = sorted((s for s in STICK if kind(s[0]) == 1), key=order)
WING = sorted({s[0] for s in STICK if kind(s[0]) == 2})
assert len(CORN) == len(CENT) == len(WING) == 24
ci = {s: k for k, s in enumerate(CORN)}; xi = {s: k for k, s in enumerate(CENT)}; wi = {p: k for k, p in enumerate(WING)}
SI = {s: k for k, s in enumerate(STICK)}
def turn_stk(s, m):                                             # image of sticker s under the block turn m
    ax, i, j, t = m
    if i <= LAY.index(s[0][ax]) <= j: M = mat(ax, t); return (ap(M, s[0]), ap(M, s[1]))
    return s
def perms(f):                                                   # f: sticker -> sticker; the action on corner stickers, wings, centres
    c = [ci[f(s)] for s in CORN]; x = [xi[f(s)] for s in CENT]; w = []
    for p in WING:
        im = {f(s)[0] for s in STICK if s[0] == p}; assert len(im) == 1; w.append(wi[im.pop()])
    return c, w, x
BLOCK = [(ax, i, j, t) for ax in AX for i in range(4) for j in range(i, min(i + 2, 4)) for t in (1, 2, 3)]
MV = [perms(lambda s, m=m: turn_stk(s, m)) for m in BLOCK]
SYMM = []                                                       # the 48 signed permutation matrices, in the order of up4.h
for p in itertools.permutations(AX):
    for sg in itertools.product((1, -1), repeat=3):
        SYMM.append([[sg[r] if c == p[r] else 0 for c in AX] for r in AX])
SY = [perms(lambda s, M=M: (ap(M, s[0]), ap(M, s[1]))) for M in SYMM]
SDET = [det(M) for M in SYMM]; ROTS = [k for k in range(48) if SDET[k] == 1]
def sgn(p): return sum(p[a] > p[b] for a in range(len(p)) for b in range(a + 1, len(p))) & 1
def img(m, p): return sum(1 << p[k] for k in range(24) if m >> k & 1)
FULL = 0xffffff
AXS = [sum(1 << k for k, s in enumerate(CENT) if axis(s[1]) == a) for a in AX]      # centre spots of the axes: RL, UD, FB
RL, UD, FB = AXS; BF = sum(1 << k for k, s in enumerate(CENT) if s[1] == (0, 0, -1))
outer = lambda m: m[1] == m[2] and m[1] in (0, 3)
H2 = [k for k, m in enumerate(BLOCK) if m[3] == 2 or (outer(m) and m[0] != 2)]
def closure(a, ps):
    seen = {a}; todo = [a]
    while todo:
        b = todo.pop()
        for p in ps:
            c = img(b, p)
            if c not in seen: seen.add(c); todo.append(c)
    return seen
LOW = sum(closure(1, [MV[k][1] for k in H2])); HIGH = FULL ^ LOW
P12 = sorted(closure(BF, [MV[k][2] for k in H2]))
PART = [wi[tuple(-c if abs(c) == 1 else c for c in p)] for p in WING]
KEEP = [k for k in range(63) if img(FB, MV[k][2]) == FB]        # keep the F/B colours on the F/B spots
CARRY = [k for k in range(63) if img(FB, MV[k][2]) in (RL, UD)] # carry them to another axis
G16 = [k for k in range(48) if img(FB, SY[k][2]) == FB]
def cost(m, met):                                               # 0 SSTM, 1 OBTM, 2 BTM, as cost() in ../stages.cpp
    return 1 if met == 2 else (1 if m[1] == 0 or m[2] == 3 else 2) if met == 1 else m[2] - m[1] + 1
nm = lambda m: [('L', 'l', 'r', 'R'), ('D', 'd', 'u', 'U'), ('B', 'b', 'f', 'F')][m[0]][m[1]] + ('' if m[1] == m[2] else [('L', 'l', 'r', 'R'), ('D', 'd', 'u', 'U'), ('B', 'b', 'f', 'F')][m[0]][m[2]]) + ' 2\''[m[3] - 1].strip()
def after(a, b): return tuple([b[z][a[z][k]] for k in range(24)] for z in range(3))  # first a, then b
if __name__ == '__main__':
    bad = 0
    def ok(c, s):
        global bad
        print(('ok    ' if c else 'FAIL  ') + s); bad += not c
    # ---- 1. up4.h --------------------------------------------------------------------------------------------------------------
    txt = open('../up4.h').read(); nums = lambda s: [int(v) for v in re.findall(r'-?\d+', s)]
    bm = [nums(l) for l in txt.split('BMV[]={')[1].split('};')[0].strip().splitlines()]
    ok(len(bm) == 63 and all(tuple(r[:4]) == BLOCK[k] and r[4:28] == MV[k][0] and r[28:52] == MV[k][1] and r[52:76] == MV[k][2] for k, r in enumerate(bm)), 'up4.h BMV: 63 block turns, corner / wing / centre permutations = own geometry')
    sy = [nums(l) for l in txt.split('SYM[48]={')[1].split('};')[0].strip().splitlines()]
    ok(len(sy) == 48 and all(r[0] == SDET[k] and r[1:25] == SY[k][0] and r[25:49] == SY[k][1] and r[49:73] == SY[k][2] for k, r in enumerate(sy)), 'up4.h SYM: determinants and all three permutations = own geometry, same order')
    arr = lambda n: nums(txt.split(n + '[24]={')[1].split('}')[0])
    ok(arr('PARTNER') == PART and sum(1 << k for k, v in enumerate(arr('WCLASS')) if v == 0) == LOW and arr('FACE') == [2 * axis(s[1]) + (sum(s[1]) > 0) for s in CENT], 'up4.h PARTNER, WCLASS (LOW), FACE')
    # ---- 2. facts about stage 2 ------------------------------------------------------------------------------------------------
    ok(len(H2) == 29 and len(P12) == 12 and bin(LOW).count('1') == 12 and all((LOW >> k ^ LOW >> PART[k]) & 1 for k in range(24)), 'H2 = 29 moves, P12 = 12 patterns, LOW = 12 positions, one per edge pair')
    ok(len(KEEP) == 43 and len(CARRY) == 4, 'of the 63 block turns 43 keep the F/B 8-set on F/B, %d carry it onto another axis (%s), %d break it' % (len(CARRY), ' '.join(nm(BLOCK[k]) for k in CARRY), 63 - 47))
    ok(all(img(LOW, SY[g][1]) in (LOW, HIGH) and img(UD, SY[g][2]) in (UD, RL) and all(img(p, SY[g][2]) in P12 and FB ^ p in P12 for p in P12) for g in G16) and len(G16) == 16, '16 symmetries keep the F/B axis; each keeps {LOW,HIGH}, {UD,RL} and P12; P12 is closed under complement')
    idx = {(tuple(a), tuple(b), tuple(c)): k for k, (a, b, c) in enumerate(MV)}
    def conj(k, g):                                             # g m g^-1, as permutations
        out = []
        for z in range(3):
            inv = [0] * 24
            for a, b in enumerate(SY[g][z]): inv[b] = a
            out.append(tuple(SY[g][z][MV[k][z][inv[a]]] for a in range(24)))
        return tuple(out)
    good = True
    for g in range(48):
        for k in range(63):
            q = idx.get(conj(k, g)); good &= q is not None and all(cost(BLOCK[q], u) == cost(BLOCK[k], u) for u in range(3))
    ok(good, 'g m g^-1 is a block turn of the same cost in all three metrics, for all 48 symmetries g and all 63 turns m')
    ok(all(sgn(SY[g][1]) == 0 for g in ROTS), 'every rotation of the whole cube is an even wing permutation')
    ok(all(bin(img(LOW, SY[g][1]) & HIGH).count('1') % 2 == 0 and all(PART[SY[g][1][k]] == SY[g][1][PART[k]] for k in range(24)) for g in ROTS), 'every rotation keeps the edge pairs and sends an even number of LOW places to HIGH (%s)' % sorted({bin(img(LOW, SY[g][1]) & HIGH).count('1') for g in ROTS}))
    # ---- 3. claim 2a: the compounds, on all 96 stickers ------------------------------------------------------------------------
    def on96(ms):                                               # permutation of the 96 stickers made by a list of block turns / matrices
        out = []
        for s in STICK:
            for m in ms: s = turn_stk(s, m) if isinstance(m, tuple) else (ap(m, s[0]), ap(m, s[1]))
            out.append(SI[s])
        return tuple(out)
    comp = {}
    for ax in (0, 1):
        for t in (1, 3):
            a = on96([(ax, 0, 0, t), (ax, 3, 3, t)]); r = mat(ax, t); b = on96([(ax, 1, 2, 4 - t), r])
            uniq = [k for k in range(48) if on96([(ax, 1, 2, 4 - t), SYMM[k]]) == a]
            ok(a == b and len(uniq) == 1 and SDET[uniq[0]] == 1 and SYMM[uniq[0]] == r, '%s then %s = inner block %s, then the whole cube turned like the outer layers: equal on all 96 stickers; rotation unique, det 1' % (nm((ax, 0, 0, t)), nm((ax, 3, 3, t)), nm((ax, 1, 2, 4 - t))))
            comp[ax, t] = (after(MV[BLOCK.index((ax, 0, 0, t))], MV[BLOCK.index((ax, 3, 3, t))]))
    ok(all((c is not None) for c in comp.values()) and {BLOCK[k] for k in CARRY} == {(ax, 1, 2, t) for ax in (0, 1) for t in (1, 3)}, 'the 4 inner blocks of the compounds are exactly the 4 turns that carry F/B to another axis')
    # every state-space fact used for the compounds follows from "it is two moves of the 43": both parts are in KEEP and H2
    ok(all(BLOCK.index((ax, l, l, t)) in KEEP and BLOCK.index((ax, l, l, t)) in H2 for ax in (0, 1) for l in (0, 3) for t in (1, 3)), 'both halves of every compound are in the 43 and in H2, so pattern, wing classes, parity follow the reviewed 43-move stage 2')
    # ---- 4. cost of every single-axis turn: with the design's moves against all block turns (whole rotations free) -------------
    for met, name in ((0, 'SSTM'), (1, 'OBTM'), (2, 'BTM')):
        for own in (True, False):                               # own: about the axis of pair A
            def dist(allowed):
                D = {(0, 0, 0, 0): 0}; norm = lambda v: tuple((c - v[0]) % 4 for c in v); lay = {0: [(0, 0, 0, 0)]}; d = 0
                while d <= max(lay):
                    for v in lay.get(d, []):
                        if D[v] != d: continue
                        for (ax, i, j, t) in BLOCK[:21]:
                            if not allowed((i, j, t)): continue
                            w = norm([(c + (t if i <= k <= j else 0)) % 4 for k, c in enumerate(v)]); nd = d + cost((ax, i, j, t), met)
                            if nd < D.get(w, 99): D[w] = nd; lay.setdefault(nd, []).append(w)
                    d += 1
                return D
            # a turn about another axis keeps A on an axis iff its two inner layers turn by the same amount mod 2 (checked next)
            keep = lambda b: own or sum(1 for k in (1, 2) if b[0] <= k <= b[1] and b[2] % 2) % 2 == 0
            A = dist(keep); B = dist(lambda b: True); more = {v: (A[v], B[v]) for v in A if A[v] != B[v]}
            print('      %s, turns about %s axis: %d classes; dearer with A kept on an axis after every move than with any block turns: %s' % (name, "A's own" if own else 'another', len(A), more or 'none'))
    ok(all((img(FB, after(after(after(MV[BLOCK.index((ax, 0, 0, 1))], MV[BLOCK.index((ax, 0, 0, 3))]), MV[BLOCK.index((ax, 1, 1, a))] if a else SY[0]), MV[BLOCK.index((ax, 2, 2, b))] if b else SY[0])[2]) in AXS) == ((a - b) % 2 == 0) for ax in (0, 1) for a in range(4) for b in range(4)), 'turning inner layers 1, 2 by a, b keeps A on some axis iff a = b mod 2')
    # ---- 5. geo.h ---------------------------------------------------------------------------------------------------------------
    f = lambda a: '{' + ','.join(map(str, a)) + '}'
    with open('geo.h', 'w') as h:
        h.write('// written by geo.py (own geometry)\n#pragma once\n#include <cstdint>\nstruct Turn{int ax,i,j,t,odd;int cost[3];const char*name;uint8_t c[24],w[24],x[24];};\nstatic const Turn TURN[63]={\n')
        for k, m in enumerate(BLOCK): h.write('{%d,%d,%d,%d,%d,{%d,%d,%d},"%s",%s,%s,%s},\n' % (*m, sgn(MV[k][1]), cost(m, 0), cost(m, 1), cost(m, 2), nm(m), f(MV[k][0]), f(MV[k][1]), f(MV[k][2])))
        h.write('};\nstruct Symm{int det;uint8_t c[24],w[24],x[24];};\nstatic const Symm SYMM[48]={\n')
        for k in range(48): h.write('{%d,%s,%s,%s},\n' % (SDET[k], f(SY[k][0]), f(SY[k][1]), f(SY[k][2])))
        h.write('};\nstatic const uint32_t M_LOW=%d,M_RL=%d,M_UD=%d,M_FB=%d,M_B=%d;\nstatic const uint32_t M_P12[12]=%s;\nstatic const uint8_t M_PART[24]=%s;\n' % (LOW, RL, UD, FB, BF, f(P12), f(PART)))
    print('geo.h written;', 'ALL OK' if not bad else '%d FAILED' % bad); sys.exit(bad > 0)
