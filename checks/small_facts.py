#!/usr/bin/env python3
"""Small facts that the paper states and Lean does not check, recomputed from the Lean definitions.

The move sets, patterns, LOW and the 48 symmetries are read from the Lean files.  Two parts, half a minute each at most:
  small_facts.py facts      sizes, the twelve patterns, the 47 turns, the legal names
  small_facts.py classes    the numbers of classes under the symmetries, by Burnside's lemma"""
import itertools, math, multiprocessing, os, random, re, sys
PART = sys.argv[1] if len(sys.argv) > 1 else ""
if PART not in ("facts", "classes"): sys.exit(__doc__)
import lean_model as L
HERE = os.path.dirname(os.path.abspath(__file__))
inv = lambda p: [p.index(i) for i in range(len(p))]
FACE3 = [L.face(3, i) for i in range(24)]
P12 = L.patterns12()
fails = 0
C, F = math.comb, math.factorial
side = lambda X: set(L.SPOTS[X])
LOWL = [i for i in range(24) if L.low(i)]
T33, T47 = L.moves("T33"), L.moves("T47")
def report(text, value, want):
    global fails
    good = value == want; fails += not good
    f = lambda x: ("no", "yes")[x] if isinstance(x, bool) else f"{x:,}" if isinstance(x, int) else str(x)
    print("ok  " if good else "BAD ", text + ":", f(value) + ("" if good else f" (expected {f(want)})"), flush=True)

SW, SX, AX, KEEP = L.SYM_W, L.SYM_X, L.SYM_AXIS, L.KEEPS
report("symmetries that keep the axis B-F", len(KEEP), 16)

# ---- counts of states
def facts():
    report("places of a pair of colours", C(24, 8), 735471)
    report("start columns of stage 2", C(16, 8) * C(8, 4) * 2, 1801800)
    report("states of stage 1", C(24, 8) * C(8, 4) * C(16, 8) * 2, 1325171647800)
    report("sets of 12 wing places", C(24, 12), 2704156)
    report("pairings of the 24 wings", math.prod(range(1, 24, 2)), 316234143225)
    report("states of merged stage 3", F(12) // 2 * 70 * 70 * 12 * 2, 28165294080000)
    report("states of stage 2, labelled", C(24, 12) * 1801800, 4872348280800)

    # ---- the 33 turns and the twelve patterns
    def centres(m): return L.turn(*m)[3]
    orbit, todo = set(), [frozenset(i for i in range(24) if FACE3[i] == 4)]
    while todo:
        p = todo.pop()
        if p in orbit: continue
        orbit.add(p); todo += [frozenset(centres(m)[i] for i in p) for m in T33]
    report("patterns made from the solved one by the 33 turns", len(orbit), 12)
    report("these are the patterns of the definition InP12", orbit == P12, True)
    report("the 33 turns keep the places of every axis", all({centres(m)[i] for i in side(X)} == side(X) for m in T33 for X in range(3)), True)
    report("33 turns, 47 turns", (len(set(T33)), len(set(T47))), (33, 47))
    report("both sets contain the inverses of their turns",
           all((a, tuple(-x % 4 for x in v)) in set(T) for T in (T33, T47) for a, v in T), True)

    # ---- block turns that can be followed by a rotation so that B and F keep their places: exactly the 47 turns
    mul = lambda h, g: [[h[c][g[c][i]] for i in range(24)] for c in range(4)]
    B63 = [m for m in L.blocks("IsBTM") if sum(x != 0 for x in m[1]) <= 2]
    ROT = L.rotations(); KROT = [r for r in ROT if {r[3][i] for i in side(2)} == side(2)]
    T47G = {str(L.turn(*m)) for m in T47}
    pairs = [(m, r) for m in B63 for r in ROT if {r[3][L.turn(*m)[3][i]] for i in side(2)} == side(2)]
    report("pairs (block turn of at most two layers, rotation) that keep the places of B and F", len(pairs), 376)
    undo = [[inv(k[c]) for c in range(4)] for k in KROT]
    report("each is one of the 47 turns, then a rotation that keeps B and F", all(any(str(mul(u, mul(r, L.turn(*m)))) in T47G for u in undo) for m, r in pairs), True)

    # ---- legal names: 2,048 sets for every pairing and sign; tested with random pairings, from the definition
    rng = random.Random(1); good = True
    for _ in range(20):
        pl = list(range(24)); rng.shuffle(pl); pr = [(pl[2 * k], pl[2 * k + 1]) for k in range(12)]; count = {1: 0, -1: 0}
        for ch in range(4096):
            phi = [0] * 24
            for k, (x, y) in enumerate(pr):
                if ch >> k & 1: x, y = y, x
                phi[LOWL[k]], phi[L.mate[LOWL[k]]] = x, y
            count[L.perm_sign(phi)] += 1
        good &= count == {1: 2048, -1: 2048}
    report("legal sets of 20 random pairings, for either sign: always 2,048", good, True)

# ---- Burnside: number of classes = average number of fixed states
def matchings(p):
    """even pairings M of LOW with HIGH places that satisfy p M p^-1 = M"""
    if p == list(range(24)): return F(12) // 2
    n = 0; M = [-1] * 24
    def rec():
        nonlocal n
        i = next((i for i in LOWL if M[i] < 0), None)
        if i is None:
            n += L.perm_sign([L.mate[M[i]] if L.low(i) else i for i in range(24)]) == 1; return
        for j in range(24):
            if L.low(j) or M[j] >= 0: continue
            a, b, done, good = i, j, [], True
            while True:
                if M[a] == b and M[b] == a: break
                if M[a] >= 0 or M[b] >= 0: good = False; break
                M[a], M[b] = b, a; done.append((a, b)); a, b = p[a], p[b]
            if good: rec()
            for a, b in done: M[a] = M[b] = -1
    rec(); return n

def classes():
    def cycles(p):
        seen, out = set(), []
        for i in range(24):
            c = []
            while i not in seen: seen.add(i); c.append(i); i = p[i]
            if c: out.append(c)
        return out
    def fixed(perm, lam, places, want):
        """labellings of the places with labels 0..3 (`want[k]` places have label k) that perm together with lam leaves fixed"""
        poly = {(0, 0, 0, 0): 1}
        for cyc in cycles(perm):
            if cyc[0] not in places: continue
            terms = []
            for l0 in range(4):
                l, e = l0, [0] * 4
                for _ in cyc: e[l] += 1; l = lam[l]
                if l == l0: terms.append(e)
            new = {}
            for k, v in poly.items():
                for e in terms:
                    n = tuple(a + b for a, b in zip(k, e))
                    if all(a <= b for a, b in zip(n, want)): new[n] = new.get(n, 0) + v
            poly = new
        return poly.get(tuple(want), 0)
    ALL = set(range(24)); SIDE, FB = side(0) | side(1), side(2)
    LAM = [(a, 1 - a, b, 5 - b) for a in (0, 1) for b in (2, 3)]                 # exchange the two colours of P; exchange the other pairs
    tot = sum(fixed(SX[s], lam, ALL, (4, 4, 8, 8)) for s in range(48) for lam in LAM)
    report("classes of stage 1 under 192 maps", 2 * tot // 192, 6902491710)
    tot = sum(fixed(SX[s], lam, SIDE, (0, 0, 8, 8)) * fixed(SX[s], lam, FB, (4, 4, 0, 0)) for s in KEEP for lam in LAM)
    report("classes of start columns under 64 maps", 2 * tot // 64, 30472)
    def fixed12(s, lam):                                                         # patterns of P12 that stay fixed
        return sum({SX[s][i] for i in p} == (set(p) if lam[0] == 0 else FB - set(p)) for p in P12)
    tot = sum(fixed(SX[s], lam, SIDE, (0, 0, 8, 8)) * fixed12(s, lam) for s in KEEP for lam in LAM)
    report("classes of start columns with one of the 12 patterns", 2 * tot // 64, 5856)

    # ---- merged stage 3: the 64 pairs (symmetry, exchange of colours) of Keeps3, and the classes of the states
    half = [FACE3] + [[FACE3[i] for i in inv(L.turn(a, (2, 2, 2, 2))[3])] for a in range(3)]
    def col(s, e, x): a = x // 2; return 2 * AX[s][a] + (1 - x % 2 if e[a] else x % 2)
    G64 = [(s, e) for s in KEEP for e in itertools.product((0, 1), repeat=3)
           if all([col(s, e, g[i]) for i in inv(SX[s])] in half for g in half)]
    report("pairs (symmetry, exchange of colours) that keep the four goals", len(G64), 64)
    def fixed_colours(s, e):
        """centre colours of stage 3 states that the pair (s, e) leaves fixed"""
        n = 1
        X, swap = [side(a) for a in range(3)], AX[s][0] != 0
        for axes in ([(0, 1)] if swap else [(0,), (1,)]):
            k = 0
            for ch in itertools.product(*[itertools.combinations(sorted(X[a]), 4) for a in axes]):
                c = [0] * 24
                for a, first in zip(axes, ch):
                    for i in X[a]: c[i] = 2 * a + (i not in first)
                k += all(c[SX[s][i]] == col(s, e, c[i]) for a in axes for i in X[a])
            n *= k
        k = 0
        for p in P12:
            c = {i: 4 + (i not in p) for i in X[2]}
            k += all(c[SX[s][i]] == col(s, e, c[i]) for i in X[2])
        return n * k
    with multiprocessing.get_context("fork").Pool(4) as pool: FM = dict(zip(KEEP, pool.map(matchings, [SW[s] for s in KEEP], chunksize=1)))
    report("classes of merged stage 3 under the 64 maps", 2 * sum(FM[s] * fixed_colours(s, e) for s, e in G64) // 64, 440113212144)

{"facts": facts, "classes": classes}[PART]()
print("all as stated" if not fails else f"{fails} DIFFERENCES"); sys.exit(fails > 0)
