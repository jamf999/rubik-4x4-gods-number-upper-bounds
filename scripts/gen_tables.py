#!/usr/bin/env python3
"""Write lean/UpperBounds/Up4Data.lean: the tables of programs/upper/up4.h as packed natural numbers.

up4.h is the header with the geometry that the search programs include (it is made by programs/upper/gen_up.py).
lean/UpperBounds/Tables.lean proves that these tables are the cube model of the Lean project under a renumbering of the
places.  Usage: python3 scripts/gen_tables.py [--check]"""
import os, re, sys
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
H = open(os.path.join(HERE, "programs/upper/up4.h")).read()
OUT = os.path.join(HERE, "lean/UpperBounds/Up4Data.lean")
ints = lambda s: [int(x) for x in s.split(",")]
rows = [(ints(a), ints(c), ints(w), ints(x)) for a, c, w, x in
        re.findall(r"^\{(\d,\d,\d,\d),\{([\d,]+)\},\{([\d,]+)\},\{([\d,]+)\}\},?$", H, re.M)]
syms = [(int(d), ints(c), ints(w), ints(x)) for d, c, w, x in
        re.findall(r"^\{(-?1),\{([\d,]+)\},\{([\d,]+)\},\{([\d,]+)\}\},?$", H, re.M)]
arr = lambda n: ints(re.search(r"%s\[24\]=\{([\d,]+)\}" % n, H).group(1))
assert len(rows) == 63 and len(syms) == 48
def pack(v, bits): return sum(x << (bits * i) for i, x in enumerate(v))
flat = lambda k, t: [x for r in t for x in r[k]]
out = ["/-! The tables of `programs/upper/up4.h`, packed; written by `scripts/gen_tables.py`.",
       "Entry `24 * m + i` of a move table is the place to which move number `m` takes the piece on place `i`. -/",
       "namespace Cube4"]
def put(name, val, doc): out.extend([f"/-- {doc} -/", f"def {name} : Nat := {val}"])
put("upMv", pack([a + 4 * i + 16 * j + 64 * t for (a, i, j, t), *_ in rows], 8), "the 63 moves: axis, first layer, last layer, quarter turns (2 bits each)")
put("upCT", pack(flat(1, rows), 5), "corner stickers under the 63 moves"); put("upWT", pack(flat(2, rows), 5), "wings under the 63 moves")
put("upXT", pack(flat(3, rows), 5), "centres under the 63 moves")
put("upSDet", pack([int(d == -1) for d, *_ in syms], 1), "which of the 48 symmetries are reflections")
put("upSCT", pack(flat(1, syms), 5), "corner stickers under the 48 symmetries"); put("upSWT", pack(flat(2, syms), 5), "wings under the 48 symmetries")
put("upSXT", pack(flat(3, syms), 5), "centres under the 48 symmetries")
put("upClass", pack(arr("WCLASS"), 1), "`WCLASS`"); put("upPartner", pack(arr("PARTNER"), 5), "`PARTNER`"); put("upFace", pack(arr("FACE"), 3), "`FACE`")
# the 48 symmetries again, in the numbers of the model (toC, toW of lean/UpperBounds/Tables.lean), with their action on turns:
# a turn about axis a becomes a turn about symAx a; the layers are reversed if symRv a; the direction is reversed if symNg a
T = open(os.path.join(HERE, "lean/UpperBounds/Tables.lean")).read()
toC, toW = (ints(re.search(r"def %s .*?:= \[([\d, ]+)\]" % n, T).group(1)) for n in ("toC", "toW"))
def model(k, to):
    v = []
    for r in syms:
        q = [0] * 24
        for i in range(24): q[to[i]] = to[r[k][i]]
        v += q
    return v
import itertools
ax, rv, ng = [], [], []
for s, (p, sg) in enumerate(itertools.product(itertools.permutations(range(3)), itertools.product((1, -1), repeat=3))):
    for a in range(3):                      # gen_up.py: new coordinate k = sg[k] * old coordinate p[k]
        k = p.index(a); r = int(sg[k] == -1); ax.append(k); rv.append(r); ng.append(r ^ int(syms[s][0] == -1))
put("symWT", pack(model(2, toW), 5), "wings under the 48 symmetries, model numbers"); put("symXT", pack(model(3, toC), 5), "centres under the 48 symmetries, model numbers")
put("symAx", pack(ax, 2), "axis of the image of a turn"); put("symRv", pack(rv, 1), "are the layers reversed?"); put("symNg", pack(ng, 1), "is the direction reversed?")
out.append("end Cube4\n")
text = "\n".join(out)
if "--check" in sys.argv:
    ok = open(OUT).read() == text; print("lean/UpperBounds/Up4Data.lean:", "agrees with up4.h" if ok else "DIFFERS"); sys.exit(not ok)
open(OUT, "w").write(text); print("wrote", OUT, len(text), "bytes")
