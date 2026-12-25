#!/usr/bin/env python3
"""Writes the example solution of the paper (48 block turns) as four rows of a table, one for each stage.

  python3 scripts/example.py            print the rows
  python3 scripts/example.py --check    compare them with the rows in main.tex
  python3 scripts/example.py --write    put them into main.tex
The solution is line 103 of programs/upper/zg8_review/finish_plain.txt.  checks/solutions.py plays it."""
import os, sys
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(HERE, "programs", "upper", "zg8_review", "finish_plain.txt"); LINE = 103
BEGIN, END = "% BEGIN scripts/example.py", "% END scripts/example.py"
f = open(SRC).read().split("\n")[LINE - 1].split("|")
n, moves = [int(x) for x in f[4].split()], f[5].split()
assert len(moves) == sum(n) == 48
EXP = {"+": "", "2": "^{2}", "-": "^{-1}"}
def tex(m): return "$%s_{%s}%s$" % (m[0], m[1:-1], EXP[m[-1]])
rows, k = [], 0
for s, a in enumerate(n, 1):
    rows.append("stage %d, $%d$ moves & %s\\\\" % (s, a, " ".join(tex(m) for m in moves[k:k + a]))); k += a
text = "\n".join(rows)
if __name__ == "__main__":
    arg = sys.argv[1] if len(sys.argv) > 1 else ""
    if not arg: print(text); sys.exit()
    p = os.path.join(HERE, "main.tex"); t = open(p).read(); i, j = t.index(BEGIN) + len(BEGIN), t.index(END)
    if arg == "--write": open(p, "w").write(t[:i] + "\n" + text + "\n" + t[j:]); print("main.tex: example written")
    else:
        same = t[i:j].strip() == text; print("example in main.tex:", "line %d of finish_plain.txt" % LINE if same else "DIFFERS"); sys.exit(not same)
