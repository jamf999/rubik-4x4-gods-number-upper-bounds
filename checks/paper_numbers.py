#!/usr/bin/env python3
"""Checks NUMBERS.md and the numbers in the paper.

  python3 checks/paper_numbers.py            the checks
  python3 checks/paper_numbers.py --small    also print the smaller numbers of the paper with their context, to be read by a person

1. Every number in the first column of NUMBERS.md occurs in a cited line, or is the value of a cited formula.  Decimals may be
   rounded.  If a row cites two sources separated by "/", the numbers of a table column must occur in both.
2. Every column of a layer table in the paper adds up to the total that NUMBERS.md gives.
3. Every number with four or more digits in main.tex occurs in NUMBERS.md."""
import glob, math, os, re, sys
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
UP = os.path.join(HERE, "programs", "upper")
read = lambda p: open(os.path.join(HERE, p), encoding="utf-8", errors="replace").read()
bad = []

# ---- the paper
def strip(t): return re.sub(r"(?<!\\)%.*", "", t)
body = strip(read("main.tex").split(r"\begin{document}")[1])
def column(tok):
    """The numbers in column k of a table of the paper; tok is tab:label[k]."""
    label, k = re.fullmatch(r"tab:(\w+)\[(\d)\]", tok).groups(); text = body
    env = next(e for e in re.findall(r"\\begin\{table\}.*?\\end\{table\}", text, re.S) if rf"\label{{tab:{label}}}" in e)
    rows = [r.split("&") for r in env.split(r"\midrule", 1)[1].split(r"\bottomrule")[0].split(r"\\")]
    cells = [r[int(k)] for r in rows if len(r) > int(k)]
    return [int("".join(re.findall(r"\d", c))) for c in cells if re.search(r"\d", c)]

# ---- the sources
cache = {}
def numbers(text):
    """The numbers of a text as strings; 1,234,567 and 1 234 567 count as 1234567, and 3.21 as 3.21."""
    text = re.sub(r"(?<=\d)(?:[,\u202f\u2009_]|\{,\})(?=\d{3}(?!\d))", "", text)
    return set(re.findall(r"\d+\.\d+|\d+", text))
def lines_of(src):
    m = re.fullmatch(r"(.+?)(?::(\d+)(?:-(\d+))?)?", src); p, a, b = m.groups()
    full = os.path.join(HERE if p.split("/")[0] in ("lean", "checks", "scripts", "programs") else UP, p)
    if not os.path.exists(full): bad.append(f"no file {src}"); return None
    if full not in cache: cache[full] = open(full, encoding="utf-8", errors="replace").read().split("\n")
    L = cache[full]
    if a is None: return "\n".join(L)
    a, b = int(a), int(b or a)
    if b > len(L) or a > b: bad.append(f"no line {src}"); return None
    return "\n".join(L[a - 1:b])
ENV = {"C": math.comb, "f": math.factorial, "cat": lambda n: math.comb(2 * n, n) // (n + 1), "round": round, "__builtins__": {}}
def found(n, pool):
    if n in pool: return True
    if "." in n:
        d = len(n.split(".")[1]); return any(abs(float(x) - float(n)) <= 0.5 * 10 ** -d + 1e-9 for x in pool)
    return False

known, rows, cols = set(), 0, 0
for i, line in enumerate(read("NUMBERS.md").split("\n"), 1):
    c = [x.strip() for x in re.split(r"(?<!\\)\|", line)[1:-1]]
    if len(c) != 3 or set(c[0]) <= set("-: ") or not re.search(r"\d", c[0]) or "`" not in c[2]: continue
    rows += 1
    groups = []                                    # the sources of the first computation and those of the recheck
    values, total = [], None
    for part in c[2].split(" / "):
        g = []
        for s in re.findall(r"`([^`]+)`", part):
            if s.startswith("= "): values.append(eval(s[2:], ENV)); continue
            if s.startswith("sum = "): total = int(s[6:]); continue
            if s.startswith("wc "): values.append(sum(open(p).read().count("\n") for p in glob.glob(os.path.join(HERE, s[3:])))); continue
            t = lines_of(s)
            if t is not None: g.append(numbers(t))
        if g: groups.append(set().union(*g))
    if c[0].startswith("tab"):
        cols += 1
        try: v = column(c[0])
        except StopIteration: bad.append(f"line {i}: no table {c[0]}"); continue
        known |= {str(x) for x in v}
        if total != sum(v): bad.append(f"line {i}: {c[0]} adds up to {sum(v):,}, not {total:,}")
        few = c[0] == "tab:s3[4]"                    # layers 11 to 14 were computed once
        for k, g in enumerate(groups):
            miss = [x for x in (v[:11] if few and k else v) if str(x) not in g]
            if miss: bad.append(f"line {i}: {c[0]}, source {k + 1} lacks {miss}")
        continue
    pool = set().union(*groups) if groups else set()
    for n in re.findall(r"\d[\d,]*\.?\d*", c[0]):
        n = n.replace(",", ""); known.add(n)
        if not found(n, pool) and not any(abs(float(n) - float(x)) < 1e-9 for x in values): bad.append(f"line {i}: {n} is not in its sources")
        if values and pool == set() and not all(float(x) == float(n) for x in values): bad.append(f"line {i}: a formula gives {values}, not {n}")
print(f"NUMBERS.md: {rows} rows, {cols} of them columns of tables")

# ---- coverage
everything = re.sub(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", "", body, flags=re.S)
everything = re.sub(r"\\(?:cite|cref|Cref|label|ref|eqref|url|path|lean|includegraphics)\*?(?:\[[^\]]*\])?\{[^}]*\}", " ", everything)
big = {m[1] or m[2] for m in re.finditer(r"\\num\{(\d+)\}|(?<![\w.])(\d{4,})(?![\w.])", everything)}
big = {n for n in big if len(n) >= 4} - {"2013", "2015", "2020", "2026"}   # years
for n in sorted(big - known, key=int): bad.append(f"the paper has {int(n):,}, which NUMBERS.md lacks")
print(f"the paper: {len(big)} different numbers of four or more digits")
if "--small" in sys.argv:
    seen = set()
    for m in re.finditer(r"(?<![\w.\\{,])(\d{2,3})(?![\w.}])", everything):
        ctx = re.sub(r"\s+", " ", everything[max(0, m.start() - 45):m.end() + 35])
        if m[1] not in known: print("not in NUMBERS.md:", m[1], "|", ctx)
for x in bad: print("PROBLEM:", x)
print("all numbers have their source" if not bad else f"{len(bad)} problems"); sys.exit(bool(bad))
