#!/usr/bin/env python3
"""replay.py -- full solutions replayed on the reviewer's own sticker model of the 4x4x4 (96 stickers, integer coordinates only).

  replay.py selftest
  replay.py run ROUTE ST3 DATA KIND N SEED      KIND = random | scramble | deep:<route> | deepopen:<route> | force:<route> | hard7

ST3 = "-" stops after stages 1 + 2 (all stage 3 start conditions are still checked); used for larger samples.
A position is made here (from pieces or by a scramble), ROUTE (route.cpp) proposes stages 1 + 2, ST3 (st3.cpp) proposes stage 3.  Every
move is applied to the stickers here, costs are counted here, and here it is checked that
  * stages 1 + 2 cost at most 18 and end at a start of merged stage 3 (all its conditions read off the stickers);
  * stage 3 costs at most 16 and ends at a reduced cube: faces of one colour in a rotation of the solved scheme, wings joined, and the
    3x3x3 that remains is legal (corner twist, edge flip, equal permutation parities).
deep / deepopen = random members of the classes at stage 1' distance 12 (all / not covered by the route switch), moved by a random symmetry;
hard7 = centres at a stage 1' target and the wings in one of the matchings that are bad at depth 6 (logs/b7_even6_control.log): stage 2'
must then take exactly 7.
"""
import itertools, os, random, subprocess, sys
V = (-3, -1, 1, 3)
STK = []
for p in itertools.product(V, repeat=3):
    for a in range(3):
        if abs(p[a]) == 3:
            STK.append((p, tuple(p[a] // 3 if k == a else 0 for k in range(3))))
IDX = {s: i for i, s in enumerate(STK)}
assert len(STK) == 96
def quarter(v, ax, t):
    v = list(v); i, j = (ax + 1) % 3, (ax + 2) % 3
    for _ in range(t): v[i], v[j] = -v[j], v[i]
    return tuple(v)
def turn(ax, lo, hi, t):
    return [IDX[(quarter(p, ax, t), quarter(n, ax, t))] if lo <= (p[ax] + 3) // 2 <= hi else i for i, (p, n) in enumerate(STK)]
def lin(perm, sg, v): return tuple(sg[k] * v[perm[k]] for k in range(3))
def rotation(perm, sg): return [IDX[(lin(perm, sg, p), lin(perm, sg, n))] for p, n in STK]
def det(perm, sg):
    inv = sum(perm[i] > perm[j] for i in range(3) for j in range(i + 1, 3))
    return (-1) ** inv * sg[0] * sg[1] * sg[2]
ALLSYM = [(p, s) for p in itertools.permutations(range(3)) for s in itertools.product((1, -1), repeat=3)]
ROT = [g for g in ALLSYM if det(*g) == 1]
assert len(ROT) == 24
def apply(col, perm):
    new = [None] * 96
    for i, j in enumerate(perm): new[j] = col[i]
    return new
def colour_of_normal(n):
    a = next(k for k in range(3) if n[k]); return 2 * a + (n[a] > 0)          # 0 L 1 R 2 D 3 U 4 B 5 F
SOLVED = [colour_of_normal(n) for _, n in STK]
def cost(ax, lo, hi, t):
    assert 0 <= lo <= hi <= 3 and (lo, hi) != (0, 3) and t in (1, 2, 3)
    return 1 if lo == 0 or hi == 3 else 2                                        # outer block turn 1, inner-only 2
MOVES = {(ax, lo, hi, t): turn(ax, lo, hi, t) for ax in range(3) for lo in range(4) for hi in range(lo, 4) if (lo, hi) != (0, 3) for t in (1, 2, 3)}
# places, in the order used by the solvers' input format
PTS = list(itertools.product(V, repeat=3))
def faceof(p): a = next(k for k in range(3) if abs(p[k]) == 3); return 2 * a + (p[a] > 0)
CEN = sorted((p for p in PTS if sum(abs(c) == 3 for c in p) == 1), key=faceof)
WIN = [p for p in PTS if sum(abs(c) == 3 for c in p) == 2]
COR = [p for p in PTS if sum(abs(c) == 3 for c in p) == 3]
CI, WI, KI = ({p: i for i, p in enumerate(x)} for x in (CEN, WIN, COR))
assert (len(CEN), len(WIN), len(COR)) == (24, 24, 8)
def normals(p): return [tuple(p[a] // 3 if k == a else 0 for k in range(3)) for a in range(3) if abs(p[a]) == 3]
PARTN = [WI[tuple(-c if abs(c) == 1 else c for c in p)] for p in WIN]
# a wing goes from place j to place i in exactly one way (one rotation), a corner in three
CARRYW = {}
for j, p in enumerate(WIN):
    for g in ROT: CARRYW.setdefault((j, WI[lin(*g, p)]), []).append(g)
assert len(CARRYW) == 576 and all(len(v) == 1 for v in CARRYW.values())
CARRYK = {}
for j, p in enumerate(COR):
    for g in ROT: CARRYK.setdefault((j, KI[lin(*g, p)]), []).append(g)
assert len(CARRYK) == 64 and all(len(v) == 3 for v in CARRYK.values())
def odd(perm):
    seen, s = set(), 0
    for i in range(len(perm)):
        n = 0
        while i not in seen: seen.add(i); i = perm[i]; n += 1
        s += max(n - 1, 0)
    return s & 1
def paint(cen, wing_at, corner):
    """cen[i] colour of centre spot i; wing_at[j] = place of wing j; corner[j] = (place, one of three rotations)"""
    col = [None] * 96
    for i, p in enumerate(CEN): col[IDX[(p, normals(p)[0])]] = cen[i]
    for j, i in enumerate(wing_at):
        g = CARRYW[(j, i)][0]
        for n in normals(WIN[j]): col[IDX[(WIN[i], lin(*g, n))]] = colour_of_normal(n)
    for j, (i, k) in enumerate(corner):
        g = CARRYK[(j, i)][k]
        for n in normals(COR[j]): col[IDX[(COR[i], lin(*g, n))]] = colour_of_normal(n)
    assert None not in col
    return col
def read(col):
    cen = [col[IDX[(p, normals(p)[0])]] for p in CEN]
    wing_at, corner = [None] * 24, [None] * 8
    for j, p in enumerate(WIN):
        hits = [i for i in range(24) if all(col[IDX[(WIN[i], lin(*CARRYW[(j, i)][0], n))]] == colour_of_normal(n) for n in normals(p))]
        assert len(hits) == 1, "wing identification"
        wing_at[j] = hits[0]
    for j, p in enumerate(COR):
        hits = [(i, k) for i in range(8) for k in range(3) if all(col[IDX[(COR[i], lin(*CARRYK[(j, i)][k], n))]] == colour_of_normal(n) for n in normals(p))]
        assert len(hits) == 1, "corner identification"
        corner[j] = hits[0]
    assert sorted(wing_at) == list(range(24)) and sorted(i for i, _ in corner) == list(range(8))
    return cen, wing_at, corner
def around(p):
    """the three normals of a corner in clockwise order seen from outside, starting with the one on the y axis"""
    x, y, z = normals(p)
    s = (p[0] > 0) ^ (p[1] > 0) ^ (p[2] > 0)      # odd number of positive coordinates: x, y, z run anticlockwise seen from outside
    return [y, x, z] if s else [y, z, x]
def twist(j, i, k):
    g = CARRYK[(j, i)][k]
    return around(COR[i]).index(lin(*g, around(COR[j])[0]))
def twist_sum(corner): return sum(twist(j, i, k) for j, (i, k) in enumerate(corner)) % 3
def ref(p):  # reference facelet of an edge place: the y facelet, else the z facelet
    ns = normals(p); return next((n for n in ns if n[1]), None) or next(n for n in ns if n[2])
def legal333(col):
    """None if the cube is a reduced cube whose 3x3x3 is legal, else the reason"""
    face = {}
    for p in CEN:
        n = normals(p)[0]
        if face.setdefault(n, col[IDX[(p, n)]]) != col[IDX[(p, n)]]: return "a face has two colours"
    g = [g for g in ROT if all(face[lin(*g, n)] == colour_of_normal(n) for n in face)]
    if len(g) != 1: return "colour scheme is not a rotation of the solved one"
    perm, sg = g[0]
    back = [0] * 96
    for i, j in enumerate(rotation(perm, sg)): back[j] = i
    col = apply(col, back)
    cen, wing_at, corner = read(col)
    assert cen == [faceof(p) for p in CEN]
    if any(wing_at[PARTN[j]] != PARTN[wing_at[j]] for j in range(24)): return "an edge is not joined"
    if twist_sum(corner): return "corner twist"
    edges = sorted({tuple(sorted((j, PARTN[j]))) for j in range(24)})
    where = {j: e for e, q in enumerate(edges) for j in q}
    eperm = [where[wing_at[q[0]]] for q in edges]
    flips = 0
    for q in edges:
        j = q[0]; i = wing_at[j]; h = CARRYW[(j, i)][0]
        flips += lin(*h, ref(WIN[j])) != ref(WIN[i])
    if flips % 2: return "edge flip"
    if odd(eperm) != odd([i for i, _ in corner]): return "permutation parity"
    return None
def orbit(start, moves, image):
    s, todo = {start}, [start]
    while todo:
        x = todo.pop()
        for m in moves:
            y = image(x, m)
            if y not in s: s.add(y); todo.append(y)
    return s
def movept(p, m): return quarter(p, m[0], m[3]) if m[1] <= (p[m[0]] + 3) // 2 <= m[2] else p
OUT = [m for m in MOVES if m[1] == m[2] and m[1] in (0, 3)]
LOW = {WI[p] for p in orbit(WIN[0], [m for m in OUT if m[0] != 2 or m[3] == 2], movept)}
assert len(LOW) == 12 and all((j in LOW) != (PARTN[j] in LOW) for j in range(24))
LOWP = sorted(LOW)
H2 = [m for m in MOVES if (m[1] == m[2] and m[1] in (0, 3) and (m[0] != 2 or m[3] == 2)) or (m[3] == 2 and m[2] - m[1] <= 1)]
P12 = orbit(frozenset(p for p in CEN if p[2] == -3), H2, lambda s, m: frozenset(movept(p, m) for p in s))
assert len(P12) == 12
def rename(col, shift): return [2 * ((c // 2 + shift) % 3) + c % 2 for c in col]
def stage3_start(col):
    """checks the conditions of a merged stage 3 start (special pair already renamed to F/B); returns the input of the stage 3 solver"""
    cen, wing_at, corner = read(col)
    for i, p in enumerate(CEN): assert cen[i] // 2 == faceof(p) // 2, "a colour pair is off its axis"
    assert frozenset(p for i, p in enumerate(CEN) if cen[i] == 4) in P12, "B pattern outside P12"
    assert all((wing_at[j] in LOW) != (wing_at[PARTN[j]] in LOW) for j in range(24)), "an edge has both wings in one class"
    assert sum(wing_at[j] in LOW for j in range(24) if j not in LOW) % 2 == 0, "odd number of relabelled edges"
    assert odd(wing_at) == 0, "odd wing parity"
    mate = [0] * 24
    for j in range(24): mate[wing_at[j]] = wing_at[PARTN[j]]
    at = {i: j for j, i in enumerate(wing_at)}
    edge = [LOWP.index(at[i] if at[i] in LOW else PARTN[at[i]]) for i in LOWP]
    mask = lambda c: sum(1 << i for i in range(24) if cen[i] == c)
    return mate, mask(3), mask(1), mask(5), odd(edge) ^ odd([i for i, _ in corner])
def random_corners(rng):
    while True:
        pl = list(range(8)); rng.shuffle(pl)
        c = [(pl[j], rng.randrange(3)) for j in range(8)]
        if twist_sum(c) == 0: return c
def random_wings(rng, parity=None):
    w = list(range(24)); rng.shuffle(w)
    if parity is not None and odd(w) != parity: w[0], w[1] = w[1], w[0]
    return w
def selftest():
    rng = random.Random(5)
    # every move keeps the piece structure; corner twist sum is invariant; quarter turns have the expected parities
    col = SOLVED
    assert legal333(col) is None
    for _ in range(300):
        m = rng.choice(list(MOVES)); col = apply(col, MOVES[m])
        cen, w, c = read(col)
        assert twist_sum(c) == 0 and paint(cen, w, c) == col
    # 3x3x3 test: scrambles by outer turns and whole rotations are legal, the three classical changes are not
    n = 0
    for _ in range(150):
        col = SOLVED
        for _ in range(rng.randrange(0, 30)): col = apply(col, MOVES[rng.choice(OUT)])
        col = apply(col, rotation(*rng.choice(ROT)))
        assert legal333(col) is None
        cen, w, c = read(col)
        j = rng.randrange(24); a, b = w[j], w[PARTN[j]]
        w2 = w[:]; w2[j], w2[PARTN[j]] = b, a
        assert legal333(paint(cen, w2, c)) == "edge flip"
        j2 = rng.choice([x for x in range(24) if x not in (j, PARTN[j])])
        w2 = w[:]; w2[j], w2[j2], w2[PARTN[j]], w2[PARTN[j2]] = w[j2], w[j], w[PARTN[j2]], w[PARTN[j]]
        assert legal333(paint(cen, w2, c)) in ("permutation parity", "edge flip")
        c2 = c[:]; c2[0], c2[1] = (c[1][0], 0), (c[0][0], 0)
        r = legal333(paint(cen, w, c2)); assert r in ("permutation parity", "corner twist"), r
        c2 = c[:]; c2[3] = (c[3][0], (c[3][1] + 1) % 3)
        assert legal333(paint(cen, w, c2)) == "corner twist"
        n += 1
    # LOW and the pattern orbit are kept by the stage 3 moves
    S3 = [m for m in MOVES if cost(*m) == 1 and m[2] - m[1] <= 1 and ((m[1] == m[2] and (m[0] != 2 or m[3] == 2)) or (m[1] != m[2] and m[3] == 2))]
    assert len(S3) == 20
    for m in S3:
        assert {WI[movept(WIN[j], m)] for j in LOW} == LOW
        assert {frozenset(movept(p, m) for p in s) for s in P12} == P12
    print("SELF TEST PASSED: %d reduced cubes accepted, and rejected after an edge flip, an exchange or a corner twist" % n)
def load_classes(fn): return [tuple(int(x, 16) for x in l.split()[:3]) + (int(l.split()[3]),) for l in open(fn)]
def position_of_class(x, rng, which=2):
    """random position whose special pair `which` (axis number of its colours) lies in the class x, moved by a random one of the 48 symmetries"""
    a, a1, b, p = x
    g = rng.choice(ALLSYM)
    spots = lambda m: [CI[lin(*g, CEN[i])] for i in range(24) if m >> i & 1]
    A, A1, B = set(spots(a)), set(spots(a1)), spots(b)
    C = [i for i in range(24) if i not in A and i not in B]
    if rng.random() < 0.5: A1 = A - A1
    if rng.random() < 0.5: B, C = C, B
    rng.shuffle(B); rng.shuffle(C)
    cen = [None] * 24
    ax = which; o1, o2 = [k for k in range(3) if k != ax]
    for i in A: cen[i] = 2 * ax + (i in A1)
    for k, i in enumerate(B): cen[i] = 2 * o1 + k % 2
    for k, i in enumerate(C): cen[i] = 2 * o2 + k % 2
    return paint(cen, random_wings(rng, p), random_corners(rng))
def hard7(k, rng):
    log = open(os.path.join(os.environ.get("RV_LOGS") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "logs"), "b7_even6_control.log")).read().splitlines()
    cols = [(l.split("pattern ")[1][:6], "b on y" in l, log[i + 1].split("e.g.")[1].split("direct")[0].split()) for i, l in enumerate(log) if l.startswith("column") and "e.g." in log[i + 1]]
    pat, on_y, pairs = cols[k % len(cols)]
    b1 = [i for i, p in enumerate(CEN) if abs(p[2]) == 3 and int(pat, 16) >> i & 1]
    cen = [None] * 24
    for i, p in enumerate(CEN):
        if abs(p[2]) == 3: cen[i] = 4 if i in b1 else 5
    for ax in (1, 0):
        sp = [i for i, p in enumerate(CEN) if abs(p[ax]) == 3]; rng.shuffle(sp)
        colour = 2 if (ax == 1) == on_y else 0
        for q, i in enumerate(sp): cen[i] = colour + q % 2
    pairs = [tuple(map(int, q.split("-"))) for q in pairs]; rng.shuffle(pairs)
    while True:
        w = [None] * 24
        for j, q in zip(LOWP, pairs):
            q = q if rng.random() < 0.5 else q[::-1]; w[j], w[PARTN[j]] = q
        if odd(w) == 0: return paint(cen, w, random_corners(rng))
def run(route, st3, data, kind, n, seed):
    rng = random.Random(int(seed)); n = int(n)
    pos, req = [], []
    kind, _, forced = kind.partition(":")
    forced = forced or "auto"
    deep = load_classes(os.path.join(data, "deepest.txt")) if kind == "deep" else load_classes(os.path.join(data, "uncovered_own.txt")) if kind == "deepopen" else None
    for number in range(n):
        if kind == "hard7":
            forced = "paperA"; col = hard7(number, rng)
        elif kind in ("random", "force"):
            cen = [c for c in range(6) for _ in range(4)]; rng.shuffle(cen)
            col = paint(cen, random_wings(rng), random_corners(rng))
        elif kind == "scramble":
            col = SOLVED
            for _ in range(200): col = apply(col, MOVES[rng.choice(list(MOVES))])
        else:
            sp = "CBA".index(forced[-1]) if forced != "auto" else 2       # axis of the special pair: A = z = 2, B = y = 1, C = x = 0
            col = position_of_class(rng.choice(deep), rng, sp)
        pos.append(col)
        cen, w, _ = read(col)
        mate = [0] * 24
        for j in range(24): mate[w[j]] = w[PARTN[j]]
        req.append("%d %s %s %s %d" % (len(req), forced, " ".join(map(str, cen)), " ".join(map(str, mate)), odd(w)))
    env = dict(os.environ, RV_DATA=data)
    out = subprocess.run([route], input="\n".join(req) + "\n", capture_output=True, text=True, env=env)
    if out.returncode: sys.exit("route failed: " + out.stdout[-400:] + out.stderr[-400:])
    info, req3 = [], []
    for line in out.stdout.splitlines():
        head, _, tok = line.partition(":")
        i, k, d, t1, n1, n2 = head.split(); i = int(i)
        col, c, tok, part = pos[i], [0, 0], tok.split(), 0
        while tok:
            x = tok.pop(0)
            if x == "#": part = 1
            elif x == "m":
                m = tuple(int(tok.pop(0)) for _ in range(4)); col = apply(col, MOVES[m]); c[part] += cost(*m)
            else:
                assert x == "r"; v = [int(tok.pop(0)) for _ in range(6)]; g = (tuple(v[:3]), tuple(v[3:])); assert g in ROT; col = apply(col, rotation(*g))
        assert sum(c) <= 18, "stages 1 + 2 cost %d" % sum(c)
        if kind == "hard7": assert c == [0, 7], c
        shift = "ABC".index(k[-1])
        mate, y, x_, z, t = stage3_start(rename(col, shift))
        req3.append("%d %s %x %x %x %d" % (i, " ".join(map(str, mate)), y, x_, z, t))
        info.append((i, k, int(d), int(t1), c, col))
    assert len(info) == n
    if st3 == "-":
        stat = {}
        for i, k, d, t1, c, col in info: stat.setdefault(k, []).append(c)
        for k, s in sorted(stat.items()): print("%-8s %5d positions: stage 1 at most %d, stage 2 at most %d, together at most %d; every end is a merged stage 3 start" % (k, len(s), max(c[0] for c in s), max(c[1] for c in s), max(map(sum, s))))
        print("HAND-OFF PASSED: %s, %d positions, seed %s" % (":".join([kind, forced]), n, seed)); return
    out3 = subprocess.run([st3], input="\n".join(req3) + "\n", capture_output=True, text=True, env=env)
    if out3.returncode: sys.exit("st3 failed: " + out3.stdout[-400:] + out3.stderr[-400:])
    stat = {}
    lines = out3.stdout.splitlines()
    assert len(lines) == n
    for line, (i, k, d, t1, c, col) in zip(lines, info):
        head, _, tok = line.partition(":")
        assert int(head.split()[0]) == i
        tok, c3 = tok.split(), 0
        while tok:
            assert tok.pop(0) == "m"
            m = tuple(int(tok.pop(0)) for _ in range(4)); col = apply(col, MOVES[m]); c3 += cost(*m)
        assert c3 <= 16, "stage 3 cost %d" % c3
        why = legal333(col)
        assert why is None, "position %d (%s): %s" % (i, k, why)
        s = stat.setdefault(k, []); s.append((d, t1, c[0], c[1], c3))
    for k, s in sorted(stat.items()):
        print("%-8s %4d positions replayed to a legal 3x3x3: stage 1 %d..%d, stage 2 %d..%d, stages 1+2 at most %d, stage 3 at most %d, total at most %d" % (
            k, len(s), min(x[2] for x in s), max(x[2] for x in s), min(x[3] for x in s), max(x[3] for x in s), max(x[2] + x[3] for x in s), max(x[4] for x in s), max(sum(x[2:]) for x in s)))
    print("REPLAY PASSED: %s, %d positions, seed %s" % (":".join([kind, forced]), n, seed))
    print("  " + " | ".join(l for l in (out.stderr + out3.stderr).splitlines()))
if __name__ == "__main__":
    if sys.argv[1:] == ["selftest"]: selftest()
    elif len(sys.argv) == 8 and sys.argv[1] == "run": run(*sys.argv[2:])
    else: sys.exit(__doc__)
