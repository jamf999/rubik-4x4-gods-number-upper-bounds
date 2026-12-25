"""Do the stage definitions in ../lean/UpperBounds/Stages.lean describe the searches that the programs made?

Breadth-first searches from the goals, with the definitions of the Lean project.  The layer sizes are compared with
those in the logs of the programs (Tables 4 to 7 and 12 of the paper).

The part `columns` reads the lists of the classes of good columns in ../programs/data and makes all their columns with the
symmetries of the Lean project.  They are the goals of stage 1 in BTM and of the second route in SSTM; the numbers of goals and of
states at distance 1 are compared.

  python3 lean_layers.py [stage3a | stage3b | stage1 | stage2 | columns | all] [--quick]
The five parts do not depend on each other and can run side by side; --quick leaves out the last layer."""
import numpy as np, os, sys, time
import lean_model as L

t0 = time.time()
bad = 0
def compare(name, got, want):
    global bad
    ok = got == want[:len(got)]
    bad += not ok
    print("%-4s %-28s %s   [%.0f s]" % ("ok" if ok else "BAD", name, got, time.time() - t0), flush=True)

def image_tables(p):
    """a permutation of 24 places as three tables for bytes of a 24-bit mask"""
    T = np.zeros((3, 256), np.uint32)
    for k in range(3):
        for b in range(256): T[k, b] = sum(1 << p[8 * k + j] for j in range(8) if b >> j & 1)
    return T
def img(T, m): return T[0][m & 255] | T[1][m >> 8 & 255] | T[2][m >> 16 & 255]

def layers(start, step, nmoves, depth):
    """start: array of 128-bit states as two uint64 columns; step(move, states) -> states"""
    void = np.dtype([("a", np.uint64), ("b", np.uint64)])
    pack = lambda s: np.unique(s.view(void).reshape(-1))
    prev, cur, sizes = np.zeros(0, void), pack(start), []
    sizes.append(len(cur))
    for _ in range(depth):
        s = cur.view(np.uint64).reshape(-1, 2)
        new = np.zeros(0, void)
        for m in range(nmoves): new = np.union1d(new, pack(step(m, s))) if len(cur) > 200000 else np.concatenate([new, pack(step(m, s))])
        new = np.unique(new)
        new = np.setdiff1d(np.setdiff1d(new, cur, assume_unique=True), prev, assume_unique=True)
        prev, cur = cur, new
        sizes.append(len(cur))
    return sizes

LOWi = {p: k for k, p in enumerate(L.LOW)}
HIGH = [L.mate[p] for p in L.LOW]
HIGHi = {p: k for k, p in enumerate(HIGH)}
FB, P12 = L.mask(L.SPOTS[2]), L.patterns12()
assert len(P12) == 12 and L.mask(L.LOW) & L.mask(HIGH) == 0

# ---- merged stage 3: M as the places of the partners of the 12 LOW places (4 bits each), the places of the
# colours U, R, B (24 bits each) and the last sign
def stage3(name, depth, want):
    T = L.moves(name)
    mv = []
    for a, v in T:
        g = L.turn(a, v)
        assert all(L.low(g[1][i]) == L.low(i) for i in range(24)), "a move of stage 3 that does not keep LOW"
        lo = [LOWi[g[1][p]] for p in L.LOW]; hi = [HIGHi[g[1][p]] for p in HIGH]
        # chi is the sign on LOW times the sign on the corner stickers
        assert L.chi(v) == L.perm_sign(lo) * L.perm_sign(g[0])
        mv.append((lo, np.array(hi, np.uint64), image_tables(g[3]), L.chi(v)))
    def code(pi, u, r, f, b):
        return [sum(int(pi[k]) << (4 * k) for k in range(12)) | (b < 0) << 48, L.mask(u) | L.mask(r) << 24 | (f_index[frozenset(f)]) << 48]
    fl = sorted(tuple(sorted(p)) for p in P12); f_index = {frozenset(p): k for k, p in enumerate(fl)}
    goals = []
    solved = {k: [i for i in range(24) if L.face(3, i) == k] for k in range(6)}
    for a in (None, 0, 1, 2):
        g = L.turn(a, (2, 2, 2, 2)) if a is not None else [list(range(24))] * 4
        im = lambda s: [g[3][i] for i in s]
        goals.append(code(range(12), im(solved[3]), im(solved[1]), im(solved[4]), 1))
    ftab = np.array([[f_index[frozenset(L.turn(a, v)[3][i] for i in p)] for p in fl] for a, v in T], np.uint64)
    def step(m, s):
        lo, hi, X, ch = mv[m]
        x, y = s[:, 0], s[:, 1]
        z = np.zeros(len(x), np.uint64)
        for k in range(12): z |= hi[(x >> np.uint64(4 * k) & np.uint64(15)).astype(np.int64)] << np.uint64(4 * lo[k])
        b = x >> np.uint64(48) & np.uint64(1)
        if ch < 0: b = b ^ np.uint64(1)
        u = img(X, (y & np.uint64(0xffffff)).astype(np.uint32)).astype(np.uint64)
        q = img(X, (y >> np.uint64(24) & np.uint64(0xffffff)).astype(np.uint32)).astype(np.uint64)
        f = ftab[m][(y >> np.uint64(48)).astype(np.int64)]
        return np.stack([z | b << np.uint64(48), u | q << np.uint64(24) | f << np.uint64(48)], 1).copy()
    compare("stage 3 " + name, layers(np.array(goals, np.uint64), step, len(T), depth), want)

# ---- stages 1 and 2: the places of the pair P (a), of its first colour (a1), of a second pair (b), the wing sign p,
# and in stage 2 the places S of the low wings
def stage12(name, T, goals, wings, depth, want):
    mv = [(image_tables(g[3]), image_tables(g[1]), int(L.perm_sign(g[1]) < 0)) for g in (L.turn(a, v) for a, v in T)]
    def step(m, s):
        X, W, odd = mv[m]
        x, y = s[:, 0], s[:, 1]
        pick = lambda z, k: (z >> np.uint64(k) & np.uint64(0xffffff)).astype(np.uint32)
        A = img(X, pick(x, 0)).astype(np.uint64) | img(X, pick(x, 24)).astype(np.uint64) << np.uint64(24) | (x >> np.uint64(48) ^ np.uint64(odd)) << np.uint64(48)
        B = img(X, pick(y, 0)).astype(np.uint64) | (img(W, pick(y, 24)).astype(np.uint64) << np.uint64(24) if wings else np.uint64(0))
        return np.stack([A, B], 1).copy()
    compare(name, layers(np.array(goals, np.uint64), step, len(T), depth), want)

def goals1(allaxes):
    out = []
    for g in (L.rotations() if allaxes else [L.rotations()[0]]):
        im = lambda s: L.mask(g[3][i] for i in s)
        for p in P12:
            for X in (0, 1): out.append([im(L.SPOTS[2]) | im(p) << 24, im(L.SPOTS[X])])
    return out
def goals2():
    return [[x, y | S << 24] for x, y in goals1(False) for S in (L.mask(L.LOW), L.mask(HIGH))]

# ---- the good columns.  A line "CLASS number c f p size share covered" of a list means: the second pair is on the c-th set of eight
# of the places 0..15 of up4.h, and the first colour of P on the f-th set of four of the places 16..23.  Only sets with the
# first place are counted, in the order of their bit masks; p = 1 is the wing sign -1.
def columns(name, file, T, want):
    C = [v for v in range(1, 1 << 16, 2) if bin(v).count("1") == 8]; F = [v for v in range(1, 256, 2) if bin(v).count("1") == 4]
    lean = lambda v, k: L.mask(L.toC[k + i] for i in range(16) if v >> i & 1)
    lines = [l.split() for l in open(os.path.join(L.HERE, "..", "programs", "data", file)) if l.startswith("CLASS")]
    good = [(lean(C[int(l[2])], 0), lean(F[int(l[3])], 16), int(l[4])) for l in lines if l[7] == "covered"]
    b, a1, p = (np.array(x, np.uint64) for x in zip(*good))
    # a state is one number: the places of P, the places of its first colour and of the second pair together, the sign
    key = lambda A, U, p: A.astype(np.uint64) | U.astype(np.uint64) << np.uint64(24) | p << np.uint64(48)
    part = lambda k: (k & np.uint64(0xffffff)).astype(np.uint32)
    SIDE, FBm = L.mask(L.SPOTS[0]) | L.mask(L.SPOTS[1]), L.mask(L.SPOTS[2]); goals = []
    for s in L.KEEPS:
        X = image_tables(L.SYM_X[s]); f, c = img(X, part(a1)), img(X, part(b))
        for e in (0, FBm):
            for d in (0, SIDE): goals.append(key(np.full(len(p), FBm, np.uint64), (f ^ np.uint32(e)) | (c ^ np.uint32(d)), p))
    goals = np.unique(np.concatenate(goals)); n = len(goals); every = []
    for X in range(3):                                                           # P on the axis X
        g = next(g for g in L.rotations() if g[3][L.SPOTS[2][0]] in L.SPOTS[X]); assert L.perm_sign(g[1]) == 1
        t = image_tables(g[3]); every.append(key(img(t, part(goals)), img(t, part(goals >> np.uint64(24))), goals >> np.uint64(48)))
    goals = np.unique(np.concatenate(every)); new = []
    for m in T:
        g = L.turn(*m); t = image_tables(g[3]); odd = np.uint64(L.perm_sign(g[1]) < 0)
        new.append(key(img(t, part(goals)), img(t, part(goals >> np.uint64(24))), goals >> np.uint64(48) ^ odd))
    compare(name, [len(good), n, len(goals), len(np.setdiff1d(np.unique(np.concatenate(new)), goals, assume_unique=True))], want)

if __name__ == "__main__":
    d = 1 if "--quick" in sys.argv else 0
    part = next((a for a in sys.argv[1:] if not a.startswith("-")), "all")
    assert part in ("all", "stage3a", "stage3b", "stage1", "stage2", "columns"), part
    if part in ("all", "stage3a"): stage3("T33", 5 - d, [4, 12, 228, 2992, 41320, 582836])
    if part in ("all", "stage3a"): stage3("T20o", 6 - d, [4, 12, 136, 1424, 14272, 136892, 1325780])
    if part in ("all", "stage3b"): stage3("T20s", 6 - d, [4, 12, 160, 1676, 18660, 211448, 2382216])
    if part in ("all", "stage1"): stage12("stage 1 target, OBTM", L.blocks("IsOBTM"), goals1(True), False, 4 - d, [72, 276, 4260, 58272, 758724])
    if part in ("all", "stage1"): stage12("stage 1 target, SSTM", L.blocks("IsSSTM"), goals1(True), False, 4 - d, [72, 276, 5556, 102072, 1815708])
    if part in ("all", "stage2"): stage12("stage 2, T47", L.moves("T47"), goals2(), True, 4 - d, [48, 288, 5904, 121216, 2451128])
    if part in ("all", "stage2"): stage12("stage 2, T28s", L.moves("T28s"), goals2(), True, 4 - d, [48, 192, 3216, 48672, 738704])
    if part in ("all", "columns"): columns("good columns, SSTM", "pilot_s2z_sstm9/classes_SSTM_ext_all_9.txt", L.blocks("IsSSTM"), [7686, 417528, 1252584, 5655912])
    if part in ("all", "columns"): columns("good columns, BTM", "pilot_s2z_btm8/classes_BTM_ext47_all_8.txt", L.blocks("IsBTM"), [6125, 315612, 946836, 5398452])
    print("all layers agree with the logs" if not bad else "%d DISAGREEMENTS" % bad)
    sys.exit(bad != 0)
