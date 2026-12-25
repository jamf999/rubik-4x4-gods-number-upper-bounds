#!/usr/bin/env python3
"""The trusted base of the Lean project: which axioms exist, and which theorem uses which.

1. The source files declare exactly the 12 axioms listed below, and none of the ways around the kernel occurs.
   Nine of them belong to the three bounds, and three to the second proof for block turns.
2. `#print axioms` (lean/UpperBounds/Audit.lean) gives for every theorem the axioms expected here.
Part 2 needs a finished `lake build` in ../lean and takes a few seconds."""
import glob, os, re, shutil, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); LEAN = os.path.join(HERE, "..", "lean")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
BTM, OBTM = {"btm_stage1", "btm_stage3"}, {"obtm_columns", "obtm_stage1", "obtm_stage3"}
SSTM = {"sstm_columns7", "sstm_stage1", "sstm_stage3"}
SECOND, CITED = {"btm2_stage1", "btm2_stage2", "btm2_last_move"}, {"cube3_diameter"}
USES = {"btm_le_49": BTM | CITED, "godsNumber_btm": BTM | CITED, "obtm_le_54": OBTM | CITED, "godsNumber_obtm": OBTM | CITED,
        "sstm_le_51": SSTM | CITED, "godsNumber_sstm": SSTM | CITED, "btm_le_49_second": SECOND | {"btm_stage3"} | CITED}
WAYS_ROUND = r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe|opaque|skipKernelTC|ofReduceBool|trustCompiler)\b"
ok = True
found = {}
for f in sorted(glob.glob(os.path.join(LEAN, "GodsNumber", "*.lean")) + glob.glob(os.path.join(LEAN, "UpperBounds", "*.lean"))):
    text = open(f).read(); name = os.path.relpath(f, LEAN)
    code = re.sub(r"/-.*?-/", "", text, flags=re.S); code = re.sub(r"--.*", "", code)
    for a in re.findall(r"^\s*axiom\s+(\w+)", code, re.M): found[a] = name
    for w in re.findall(WAYS_ROUND, code): ok = False; print("NOT ALLOWED:", w, "in", name)
for f in sorted(set(found.values())): print(f + ":", ", ".join(a for a in found if found[a] == f))
want = BTM | OBTM | SSTM | SECOND | CITED
print(len(found), "axioms in the sources;", "as expected" if set(found) == want else "NOT AS EXPECTED"); ok &= set(found) == want
lake = shutil.which("lake") or os.path.join(os.path.expanduser("~"), ".elan", "bin", "lake")
if not os.path.exists(lake): print("lake not found: part 2 skipped"); sys.exit(1)
out = subprocess.run([lake, "env", "lean", "UpperBounds/Audit.lean"], cwd=LEAN, capture_output=True, text=True)
if out.returncode: print(out.stdout[-2000:], out.stderr[-2000:]); sys.exit(1)
rows = re.findall(r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", out.stdout, re.S)
for thm, axs in rows:
    used = {a.strip().removeprefix("Cube4.") for a in axs.split(",") if a.strip()}
    own = sorted(used - STANDARD); good = set(own) == USES.get(thm.split(".")[-1], set()); ok &= good
    print("ok  " if good else "BAD ", thm.ljust(28), "Lean:", ", ".join(sorted(used & STANDARD)) or "none", "| project:", ", ".join(own) or "none")
missing = set(USES) - {t.split(".")[-1] for t, _ in rows}
if missing: ok = False; print("missing from Audit.lean:", missing)
print(len(rows), "theorems;", "all as expected" if ok else "SOMETHING IS WRONG"); sys.exit(not ok)
