#!/usr/bin/env python3
"""Draws the cube of Figure 2 of the paper (label fig:cube): the faces U, F and R with the LOW and the HIGH wing places.

  python3 scripts/figure_cube.py            print the TikZ lines
  python3 scripts/figure_cube.py --check    compare them with the lines in main.tex
  python3 scripts/figure_cube.py --write    put them into main.tex
The kind of every sticker, and LOW, come from the Lean files (checks/lean_model.py)."""
import math, os, sys
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, "checks")); sys.dont_write_bytecode = True
import lean_model as L
BEGIN, END = "% BEGIN scripts/figure_cube.py", "% END scripts/figure_cube.py"
def coord(k, c, i): return (L.TAB["cellT"] >> (8 * (24 * c + i))) % 256 // 6 ** k % 6
COS = math.cos(math.radians(30))
def screen(x, y, z): return f"({COS * (x - z):.3f},{y - (x + z) / 2:.3f})"
out = []
for f in (3, 5, 1):                                     # the faces U, F, R
    for c in range(4):
        for i in range(24):
            if L.face(c, i) != f: continue
            a = f // 2; b, d = [k for k in range(3) if k != a]
            q = []
            for u, v in ((0, 0), (1, 0), (1, 1), (0, 1)):
                p = [0, 0, 0]; p[a] = 4; p[b] = coord(b, c, i) - 1 + u; p[d] = coord(d, c, i) - 1 + v; q.append(screen(*p))
            kind = {0: "corner", 3: "centre"}.get(c) or ("low" if L.low(i) else "high")
            out.append(f"\\draw[{kind}] {' -- '.join(q)} -- cycle;")
tikz = "\n".join(sorted(out))
if __name__ == "__main__":
    arg = sys.argv[1] if len(sys.argv) > 1 else ""
    if not arg: print(tikz); sys.exit()
    p = os.path.join(HERE, "main.tex"); text = open(p).read(); i, j = text.index(BEGIN) + len(BEGIN), text.index(END)
    if arg == "--write": open(p, "w").write(text[:i] + "\n" + tikz + "\n" + text[j:]); print("main.tex: figure written")
    else:
        same = text[i:j].strip() == tikz; print("figure in main.tex:", "as computed from the Lean files" if same else "DIFFERS"); sys.exit(not same)
