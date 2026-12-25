"""The cube model and the stage definitions of the Lean project, for the checks in this folder.

The tables are read from ../lean/GodsNumber/Data.lean and the move sets from ../lean/UpperBounds/Stages.lean, so
that the checks speak about the text that Lean compiles.  The predicates `low`, `InP12` and `chi` are written
out again in Python, next to the Lean names they stand for."""
import os, re
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "lean")
_data = open(os.path.join(LEAN, "GodsNumber", "Data.lean")).read()
TAB = {n: int(v) for n, v in re.findall(r"def (\w+) : Nat := (\d+)", _data)}
_stages = open(os.path.join(LEAN, "UpperBounds", "Stages.lean")).read()

def r(a, c, i): return (TAB["rotT%d" % a] >> (5 * (24 * c + i))) % 32
def lay(a, c, i): return (TAB["layT%d" % a] >> (2 * (24 * c + i))) % 4
def face(c, i): return (TAB["faceT"] >> (3 * (24 * c + i))) % 8

def turn(a, v):
    """Cube4.turn a v: for each class of stickers the list of the images of its 24 places"""
    out = []
    for c in range(4):
        row = []
        for i in range(24):
            j = i
            for _ in range(v[lay(a, c, i)]): j = r(a, c, j)
            row.append(j)
        out.append(row)
    return out

# ---- move sets, parsed from Stages.lean
_lists = {}
for name, body in re.findall(r"def (\w+) \(a : Fin 3\) : List Turn :=\s*\[(.*?)\]\n", _stages, re.S):
    _lists[name] = [tuple(map(int, v.split(","))) for v in re.findall(r"!\[([\d,]+)\]", body)]
def moves(name):
    """the list of turns (axis, (v0, v1, v2, v3)) that Stages.lean calls `name`"""
    body = re.search(r"def %s : List Turn := (.*)" % name, _stages).group(1)
    out = []
    for part in body.split("++"):
        w = part.split()
        out += moves(w[0]) if len(w) == 1 else [(int(w[1]), v) for v in _lists[w[0]]]
    return out
def blocks(ok):
    """MovesOf ok, for ok in IsBTM, IsSSTM, IsOBTM"""
    out = []
    for a, lo, hi, t in product(range(3), range(4), range(4), (1, 2, 3)):
        good = {"IsBTM": lo <= hi and not (lo == 0 and hi == 3), "IsSSTM": lo == hi,
                "IsOBTM": lo <= hi and (lo == 0 or hi == 3) and not (lo == 0 and hi == 3)}[ok]
        if good: out.append((a, tuple(t if lo <= l <= hi else 0 for l in range(4))))
    return out

# ---- wing places
_mate = int(re.search(r"def mateT : ℕ := (\d+)", _stages).group(1))
mate = [(_mate >> (5 * i)) % 32 for i in range(24)]
def low(i):
    n = sum(lay(a, 1, i) <= 1 for a in range(3)) + (lay(2, 1, i) in (1, 2))
    return n % 2 == 0
LOW = [i for i in range(24) if low(i)]

# ---- centres: colours 0 L 1 R 2 D 3 U 4 B 5 F
axis_of = lambda k: k // 2
SPOTS = [[i for i in range(24) if axis_of(face(3, i)) == X] for X in range(3)]
bits = {i: (lay(0, 3, i) == 2, lay(1, 3, i) == 2, face(3, i) == 5) for i in SPOTS[2]}
def patterns12():
    """the twelve sets of B/F places that InP12 allows for the first colour"""
    out = set()
    for al, be, ga, ep in product((0, 1), repeat=4):
        if (al, be, ga) in ((0, 0, 0), (1, 1, 1)): continue
        out.add(frozenset(i for i, (x, y, z) in bits.items() if (al & x) ^ (be & y) ^ (ga & z) == ep))
    return out
def chi(v): return (-1) ** ((v[1] == 2) + (v[2] == 2))

def perm_sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        n = 0
        while i not in seen: seen.add(i); i = p[i]; n += 1
        if n and n % 2 == 0: s = -s
    return s
def mask(it): return sum(1 << i for i in it)

# ---- the 48 symmetries, from the numbers of UpperBounds/Up4Data.lean (functions symFun, symAxis of SymTables.lean), and the
# translation toC of the centre places of up4.h
_text = "".join(open(os.path.join(LEAN, "UpperBounds", f)).read() for f in ("Up4Data.lean", "SymTables.lean", "Tables.lean"))
_num = {n: int(v, 0) for n, v in re.findall(r"def (sym\w+) : (?:ℕ|Nat) := (0x[0-9a-fA-F]+|\d+)", _text)}
SYM_W = [[(_num["symWT"] >> (5 * (24 * s + i))) % 32 for i in range(24)] for s in range(48)]
SYM_X = [[(_num["symXT"] >> (5 * (24 * s + i))) % 32 for i in range(24)] for s in range(48)]
SYM_AXIS = [[(_num["symAx"] >> (2 * (3 * s + a))) % 4 for a in range(3)] for s in range(48)]
KEEPS = [s for s in range(48) if SYM_AXIS[s][2] == 2]
toC = [int(x) for x in re.search(r"def toC \(i : ℕ\) : Fin 24 := \[([\d, ]+)\]", _text).group(1).split(",")]

# ---- the 24 rotations, as words of quarter turns of the whole cube
def rotations():
    one = [list(range(24)) for _ in range(4)]
    gens = [turn(a, (1, 1, 1, 1)) for a in range(3)]
    found, todo = [one], [one]
    while todo:
        g = todo.pop()
        for q in gens:
            h = [[q[c][g[c][i]] for i in range(24)] for c in range(4)]
            if h not in found: found.append(h); todo.append(h)
    assert len(found) == 24
    return found
