#!/usr/bin/env python3
"""Writes programs/MANIFEST.txt: SHA-256, size in bytes and path of every file in programs/.

  python3 scripts/manifest.py            write the list
  python3 scripts/manifest.py --check    compare the files with the list, and those in programs/data/ with the table in DATA.md"""
import hashlib, os, re, sys
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(HERE, "programs")
LIST = os.path.join(OUT, "MANIFEST.txt")
HEAD = """# SHA-256, size in bytes and path of every file in programs/, written by scripts/manifest.py.
# The sums belong to the files as they are published here.  For publication the files were edited: local paths were replaced, and comments, notes
# and some scripts were shortened (programs/README.md, last section).  So these are not the sums of the files at the time of the runs.
# The files in data/ are unchanged; their sums are also in DATA.md.
"""

def rows():
    for r, ds, fs in os.walk(OUT):
        ds[:] = [d for d in ds if d != "__pycache__"]
        for f in fs:
            p = os.path.join(r, f)
            if p == LIST or f == ".DS_Store": continue
            b = open(p, "rb").read(); yield os.path.relpath(p, OUT).replace(os.sep, "/"), len(b), hashlib.sha256(b).hexdigest()

if __name__ == "__main__":
    new = {p: (h, n) for p, n, h in rows()}
    if "--check" not in sys.argv:
        open(LIST, "w").write(HEAD + "".join(f"{h}  {n:>8}  {p}\n" for p, (h, n) in sorted(new.items())))
        print("programs/MANIFEST.txt:", len(new), "files written"); sys.exit()
    text = open(LIST).read() if os.path.exists(LIST) else ""
    old = {p: (h, int(n)) for h, n, p in re.findall(r"^([0-9a-f]{64}) +(\d+)  (.+)$", text, re.M)}
    for p in sorted(set(old) | set(new)):
        if old.get(p) != new.get(p): print("programs/" + p + ":", "not in the list" if p not in old else "missing" if p not in new else "changed")
    print(f"programs/MANIFEST.txt: {len(new)} files,", "all as listed" if old == new else "NOT AS LISTED")
    # the table of the large files; those marked with (c) are in programs/data/
    table = re.findall(r"^\| `([^`]+)`( \(c\))? \| ([\d,]+) \| `([0-9a-f]{64})` \|", open(os.path.join(HERE, "DATA.md"), encoding="utf-8").read(), re.M)
    here = {"data/" + p: (h, int(n.replace(",", ""))) for p, c, n, h in table if c}
    good = here == {p: v for p, v in new.items() if p.startswith("data/")}
    total = sum(int(n.replace(",", "")) for _, _, n, _ in table) / 1e9
    print(f"DATA.md: {len(table)} files, {total:.2f} GB;", f"the {len(here)} files in programs/data/ are" if good else "THE FILES IN programs/data/ ARE NOT", "as listed")
    sys.exit(old != new or not good)
