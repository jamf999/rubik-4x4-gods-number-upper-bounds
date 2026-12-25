#!/usr/bin/env python3
"""Compares numbers in the paper with numbers that other people have published.

The proof does not use these sources; the comparison is an extra test of the programs.  They were read on 24 December 2026.
  R  T. Rokicki, forum post of 3 March 2015, http://forum.cubeman.org/?q=node/view/541: stage 3 in all three metrics.
  C  S. Chen, comments of 7 and 9 March 2015 on the same page: the first stage with the wing sign, in OBTM and SSTM.
  K  V. Kuznetsov, github.com/AnanasClassic/4x4x4-obtm-54-research, July 2026.
     research/certificates/independent_phase1_distance_check_v1.json: the classes of the first stage in OBTM.  S. Seth has the same numbers (An
     Upper Bound of 52 Outer Block Turns (OBTM) for the 4x4x4 Cube, version 2.1, doi 10.5281/zenodo.25507781, Table 3).
     research/reports/LOCAL_D18_EXACT_RESULT.md: the wing sets (up to complement) that stage 2 reaches in OBTM from the ends of the first
     stage, if the special pair never leaves its faces.
  B  J. Byun, A computer-assisted proof that the 4x4x4 Rubik cube can be solved in at most 52 SST moves, version 1.1,
     doi 10.5281/zenodo.24529895, STAGE_TABLES.md: the classes of the first stage in SSTM.
R and C count states once that differ only by an exchange of two colours of a pair (or of two pairs) in two places, so each of
their numbers must be a quarter of ours.  K and B count the same classes as we do.  Lee's words for stage 3 in BTM: see lee_words.py.
For K the program programs/upper/paper_combo/families.cpp is compiled with one more condition: a move is skipped if it takes the
special pair off its two faces.  Without this condition stage 2 reaches a few more wing sets.  Needs clang++ on a Mac; else skipped."""
import os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
R_OBTM = [1, 3, 34, 356, 3568, 34223, 331445, 3279289, 32869934, 322793264, 3071165269, 28175871844, 230035097211, 1381997542963,
          3877591153596, 1518183963004, 1909413996]
R_SSTM = [1, 3, 40, 419, 4665, 52862, 595554, 6828900, 78698572, 890241566, 9649560534, 97220792244, 796714246234, 3582837239094,
          2544863842658, 9061416654]
R_BTM = [1, 3, 49, 600, 7814, 102809, 1348606, 17868420, 234452146, 2974523970, 35959010450, 380135222472, 2571726262872,
         3958934429976, 91340289756, 56]
C_OBTM = [18, 69, 1065, 14568, 189681, 2537226, 33898614, 447656853, 5687780520, 59648805336, 224177549964, 41293642932, 835104]
C_SSTM = [18, 69, 1389, 25518, 453927, 7727601, 126786132, 1950578616, 23270432490, 144462585438, 158996852112, 2477468640]
K_OBTM = [4, 9, 41, 406, 4421, 54523, 712560, 9349475, 118573717, 1242871835, 4670577531, 860329718, 17470]
B_SSTM = [4, 10, 50, 675, 10009, 163746, 2653809, 40686227, 484931484, 3009862125, 3312563294, 51620277]
K_SIX = [42942, 43712, 40386, 79482, 40386, 43712]          # at most 6 moves, for the six patterns of the special pair
K_COMMON = 155174                                             # at most 7 moves, common to all six
OURS_COMMON = 156350                                          # the same without the condition, paper_combo/logs/families_obtm7_common.log

def column(name, label, k):
    t = re.sub(r"(?<!\\)%.*", "", open(os.path.join(HERE, name), encoding="utf-8").read())
    env = next(e for e in re.findall(r"\\begin\{table\}.*?\\end\{table\}", t, re.S) if rf"\label{{{label}}}" in e)
    rows = [r.split("&") for r in env.split(r"\midrule", 1)[1].split(r"\bottomrule")[0].split(r"\\")]
    cells = [r[k] for r in rows if len(r) > k]
    return [int(m[1]) for c in cells for m in [re.search(r"\\num\{(\d+)\}", c)] if m]

ok = True
def compare(what, ours, theirs, factor):
    global ok
    good = ours == [factor * x for x in theirs]; ok &= good
    print(f"{'equal    ' if good else 'DIFFERENT'} {what}: {len(theirs)} distances" + (f", ours = {factor} times theirs" if factor > 1 else ""))

compare("stage 3 in OBTM, Rokicki 2015", column("main.tex", "tab:s3", 1), R_OBTM, 4)
compare("stage 3 in SSTM, Rokicki 2015", column("main.tex", "tab:s3", 2), R_SSTM, 4)
compare("stage 3 in BTM with 29 turns, Rokicki 2015", column("main.tex", "tab:s3", 3), R_BTM, 4)
compare("first stage in OBTM, states, Chen 2015", column("main.tex", "tab:s1obtm", 2), C_OBTM, 4)
compare("first stage in OBTM, classes, Kuznetsov 2026 and Seth 2026", column("main.tex", "tab:s1obtm", 1), K_OBTM, 1)
compare("first stage in SSTM, states, Chen 2015", column("main.tex", "tab:s1sstm", 1), C_SSTM, 4)
log = open(os.path.join(HERE, "programs/upper/paper_combo/pilot/logs/build_SSTM_p12.log")).read()     # the classes are not in the paper
later = [int(n) for n in re.findall(r"^d= *\d+  classes +(\d+)", log, re.M)]
compare("first stage in SSTM, classes, Byun 2026", [int(re.search(r"TOTAL classes (\d+)", log)[1]) - sum(later)] + later, B_SSTM, 1)

def families():
    """The numbers of wing sets up to complement: for each even column with at most 6 moves, and common to all with at most 7."""
    src = os.path.join(HERE, "programs/upper/paper_combo")
    t = open(os.path.join(src, "families.cpp")).read()
    for call, state in (("applyMove(m, s);", "u"), ("applyMove(m2, u);", "v")):       # the added condition
        line = next(l for l in t.split("\n") if l.strip() == f"St {state} = {call}")
        assert t.count(line + "\n") == 1
        t = t.replace(line + "\n", line + f" if (axisOf({state}.a) < 0) continue;\n")
    line = "  stats(bmLo, K - 1);\n"
    assert t.count(line) == 1
    t = t.replace(line, r"""  printf("columns:");
  for (int c = 0; c < 48; c += 2) { u64 n = 0; for (size_t w = 0; w < WORDS; w++) n += __builtin_popcountll(bmLo[c * WORDS + w]); printf(" %llu", n / 2); }
  printf("\n");
""" + line)
    with tempfile.TemporaryDirectory() as d:
        open(os.path.join(d, "f.cpp"), "w").write(t)
        subprocess.run(["clang++", "-O3", "-std=c++17", "-mcpu=native", "-w", "-I", src, "-o", os.path.join(d, "f"), os.path.join(d, "f.cpp")], check=True)
        out = subprocess.run(["nice", os.path.join(d, "f"), "1", "7", "24"], check=True, capture_output=True, text=True,
                             env={**os.environ, "M12_MEMCAP": "1500000000", "M12_THREADS": "4"}).stdout
    six = [int(x) for x in re.search(r"columns:([\d ]+)", out)[1].split()]
    return six, int(re.findall(r"par = 0: intersection over its 24 columns.*?= (\d+) cuts", out)[1])

if sys.platform == "darwin" and shutil.which("clang++"):
    six, common = families()                                  # 24 columns: twelve patterns and two places for the other pairs
    good = sorted(six) == sorted(4 * K_SIX); ok &= good
    print("equal    " if good else "DIFFERENT", "stage 2 in OBTM, wing sets reached with 6 moves, Kuznetsov 2026: the six numbers", *K_SIX)
    good = common == K_COMMON; ok &= good
    print("equal    " if good else "DIFFERENT", f"stage 2 in OBTM, wing sets reached with 7 moves from every end of stage 1, Kuznetsov 2026: {common}")
    print(f"          ({OURS_COMMON} if the special pair may leave its faces and come back, as in our stage 2)")
else: print("skipped   the comparison of stage 2 (needs clang++ on a Mac)")
print("all published numbers agree with ours" if ok else "SOMETHING DIFFERS"); sys.exit(not ok)
