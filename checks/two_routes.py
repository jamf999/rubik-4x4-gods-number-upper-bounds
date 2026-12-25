#!/usr/bin/env python3
"""The scan for SSTM <= 51 with exactly the two routes of the proof, made with the search program scan2.cpp.

The first scan of the project (programs/upper/paper_combo/pilot/logs/scan2_SSTM16.log) had more routes switched on.  The review
found that two are enough.  This script repeats the scan with 9 + 7 moves through the targets and 7 + 9 moves through the
columns that are good for 9 turns, and compares the classes that remain with the list of the review,
programs/data/sstm51_review/unc_min.txt.

  python3 checks/two_routes.py [FOLDER [LIST]] > checks/output/two_routes.txt
FOLDER holds the data folders stage1p_sstm51_p12, stage1p_sstm_zg9 and pilot_s2z_sstm9; the default is $CUBE_DATA.
LIST is a file to which the classes that remain are written, as input for rowcert_t.
Needs clang++ on macOS and 1.9 GB of memory; the scan takes 5 to 7 minutes with 6 threads.  Not part of run_all.sh."""
import os, shutil, struct, subprocess, sys, tempfile
import classes51 as K
data = sys.argv[1] if len(sys.argv) > 1 else os.environ.get("CUBE_DATA")
if not data: sys.exit("no data folder: set CUBE_DATA, or give the folder as the first argument (see DATA.md)")
data = os.path.abspath(data)
with tempfile.TemporaryDirectory() as tmp:
    home = os.path.join(tmp, "data"); os.makedirs(os.path.join(home, "out"))      # the program writes only below its CUBE_DATA
    for d in ("stage1p_sstm51_p12", "stage1p_sstm_zg9", "pilot_s2z_sstm9"): os.symlink(os.path.join(data, d), os.path.join(home, d))
    pilot = os.path.join(K.UPPER, "paper_combo", "pilot"); exe = os.path.join(tmp, "scan2")
    subprocess.run(["clang++", "-O3", "-std=c++17", "-mcpu=native", "-w", "-o", exe, "scan2.cpp"], cwd=pilot, check=True)
    good = os.path.join(home, "pilot_s2z_sstm9", "good_SSTM_ext_9.bits")
    clean = {k: v for k, v in os.environ.items() if not k.startswith(("SC_", "M12_"))}               # settings of the program
    r = subprocess.run(["nice", "-n", "10", exe, "SSTM", "16", "scan", "out", "two_routes.bin"], capture_output=True, text=True, env={**clean,
        "CUBE_DATA": home, "M12_DATA": os.path.join(tmp, "m12"), "M12_THREADS": "6", "M12_MEMCAP": "2600000000",
        "SC_ROUTES": "p12:stage1p_sstm51_p12:9,zg:stage1p_sstm_zg9:7:" + good})
    print(r.stdout.replace(tmp + "/", "").rstrip(), r.stderr.rstrip(), flush=True)
    if len(sys.argv) > 2: shutil.copyfile(os.path.join(home, "out", "two_routes.bin"), sys.argv[2])
    left = [n for n, in struct.iter_unpack("<Q", open(os.path.join(home, "out", "two_routes.bin"), "rb").read())]
mine = {K.least(*K.decode(n)) for n in left}
review = {K.least(*K.from_review(*map(int, l.split()))) for l in open(os.path.join(K.HERE, "..", "programs", "data", "sstm51_review", "unc_min.txt"))}
print("classes left: %d here, %d in the list of the review, %d in both" % (len(mine), len(review), len(mine & review)))
same = len(left) == len(mine) == 16021 and mine == review
print("the same classes" if same else "DIFFERENT CLASSES"); sys.exit(not same)
