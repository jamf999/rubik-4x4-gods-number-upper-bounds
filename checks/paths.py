#!/usr/bin/env python3
"""Every file that the Lean comments, the READMEs, the notes and the paper name must be in this archive, and every Lean name in
the paper must be declared in the Lean files.

A path may be given relative to the folder of the text that names it, to the folder logs/ in it, to the archive, or to one of the
folders in ROOTS.  With `path:12` or `path:12-20` the line must exist too.  Not in the archive are the large data files, which
must be in the table of DATA.md, and the files in WRITTEN, which the programs write while they run."""
import os, re, sys
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOTS = ["", "programs", "programs/upper", "programs/upper/paper_combo", "programs/upper/paper_combo/pilot", "programs/upper/paper_combo/pilot/logs",
         "programs/upper/ms3_review", "programs/upper/zg8_review", "programs/upper/sstm51_review", "lean", "lean/GodsNumber", "lean/UpperBounds",
         "checks", "checks/output", "scripts"]
EXT = r"(?:cpp|h|py|sh|log|md|txt|lean|out|toml|json|gz|bib|tex|pdf)"
WRITTEN = {"programs/upper/zg8_review/README.md": ("sol_random.txt", "sol_deep.txt", "sol_hard.txt")}
read = lambda p: open(os.path.join(HERE, p), encoding="utf-8", errors="replace").read()
data = {m[0] for m in re.findall(r"^\| `([^`]+)`( \(c\))? \| [\d,]+ \| `[0-9a-f]{64}` \|", read("DATA.md"), re.M)}
data |= {d.split("/")[-1] for d in data}
def find(p, folder):
    for r in [folder, folder + "/logs"] + ROOTS:
        q = os.path.normpath(os.path.join(HERE, r, p))
        if os.path.isfile(q): return q
def check(name, pat):
    n, bad = 0, []
    for m in re.finditer(pat, read(name)):
        p, a, b = m.group(1).replace("\\_", "_").replace("\\#", "#"), m.group(2), m.group(3)
        n += 1; q = find(p, os.path.dirname(name))
        if not q and (p in data or p in WRITTEN.get(name, ())): continue
        if not q: bad.append(p); continue
        last = int(b or a or 0)
        if last and last > sum(1 for _ in open(q, errors="replace")): bad.append(f"{p}:{last} (line missing)")
    print(f"{name}: {n} paths, {len(bad)} missing"); [print("   ", b) for b in sorted(set(bad))]; return not bad
ok = True
tick = r"`([\w./+-]+\.%s)(?::(\d+)(?:-(\d+))?)?`" % EXT
texts = ["lean/UpperBounds/" + f for f in sorted(os.listdir(os.path.join(HERE, "lean/UpperBounds"))) if f.endswith(".lean")]
for r, ds, fs in os.walk(HERE):
    ds[:] = sorted(d for d in ds if not d.startswith("."))
    texts += sorted(os.path.relpath(os.path.join(r, f), HERE).replace(os.sep, "/") for f in fs if f.endswith(".md"))
for f in texts: ok &= check(f, tick)
ok &= check("main.tex", r"\\path\{([^{}]+?\.%s)(?::(\d+)(?:-(\d+))?)?\}" % EXT)
declared = set()
for d in ("lean/UpperBounds", "lean/GodsNumber"):
    for f in os.listdir(os.path.join(HERE, d)):
        for n in re.findall(r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*(?:theorem|lemma|def|axiom|structure|abbrev|inductive)\s+([\w.']+)",
                            read(d + "/" + f), re.M): declared |= {n, n.split(".")[-1]}
names = {n.replace("\\_", "_") for n in re.findall(r"\\lean\{([\w.'\\]{2,})\}", read("main.tex"))}
bad = sorted(n for n in names - {"UpperBounds", "GodsNumber", "sorry", "native_decide"} if n not in declared and n.split(".")[-1] not in declared)
print(f"main.tex: {len(names)} Lean names, {len(bad)} not declared", *bad); ok &= not bad
sys.exit(not ok)
