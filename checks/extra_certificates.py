#!/usr/bin/env python3
"""The certificates for the last 56 classes in the proof of SSTM <= 51, checked with a program that made neither of them.

The route with 9 + 7 moves and the route with 7 + 9 moves leave 16,021 classes of states.  For 15,965 of them rowcert_t.cpp found
certificates, and the program of the review checked them.  For the other 56 classes there are two sets of certificates:
  A  made by the program of the review: programs/upper/sstm51_review/extra56_words.txt.  This script rewrites them in the
     numbering of the search programs;
  B  made by rowcert_t.cpp: programs/data/sstm51_min/extra56.bin.certs_sample56_seed2026.txt.
Both sets are given to cert_t.cpp, the checker of the review of the older bound 52, with 16 instead of 17 moves.  It shares
no code with the review of the bound 51 and none with rowcert_t.cpp.

  python3 checks/extra_certificates.py        needs clang++ on macOS; 0.4 GB for each set, less than a minute"""
import os, re, struct, subprocess, sys, tempfile
import classes51 as K
FIRST = os.path.join(K.HERE, "..", "programs", "data", "sstm51_min", "extra56.bin.certs_sample56_seed2026.txt")
A, B, conj = {}, {}, None                                                        # class number -> words
for line in open(os.path.join(K.UPPER, "sstm51_review", "extra56_words.txt")):
    f = line.split()
    if f[0] == "C": n, conj = next(K.numbers(*K.from_review(*map(int, f[1:5])))); A[n] = []
    else: A[n].append([conj[K.TURN[m]] for m in f[1:]])
for line in open(FIRST):
    f = line.split()
    if f[0] == "word": B[n].append(list(map(int, f[1:])))
    else: n = int(f[0]); assert "CERT" in f; B[n] = []
same = {K.least(*K.decode(n)) for n in A} == {K.least(*K.decode(n)) for n in B}
ok = same and len(A) == len(B) == 56
print("the two sets are for the same %d classes" % len(A) if ok else "DIFFERENT CLASSES", flush=True)
with tempfile.TemporaryDirectory() as tmp:
    build = [subprocess.Popen(["clang++", "-O3", "-std=c++17", "-mcpu=native", "-w", "-o", os.path.join(tmp, exe), os.path.basename(src)],
                              cwd=os.path.join(K.UPPER, os.path.dirname(src)))
             for src, exe in (("sstm52_review/geocheck.cpp", "geocheck"), ("paper_combo/pilot/cert_t.cpp", "cert_t"))]
    assert not any([b.wait() for b in build]), "compiler"
    subprocess.run(["./geocheck", "map.txt"], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
    runs = []
    for name, S in (("A", A), ("B", B)):
        open(os.path.join(tmp, name + ".bin"), "wb").write(struct.pack("<%dQ" % len(S), *S))
        open(os.path.join(tmp, name + ".txt"), "w").write("".join("%d\n" % n + "".join("  word " + " ".join(map(str, w)) + "\n" for w in W) for n, W in S.items()))
        runs.append(subprocess.Popen(["./cert_t", "map.txt", name + ".bin", name + ".txt", "/dev/null"], cwd=tmp, stdout=subprocess.PIPE, text=True,
                                     env={**os.environ, "R52_T": "16", "R52_THREADS": "2"}))
    for name, S, r in zip("AB", (A, B), runs):
        out = r.communicate()[0]; good = "certified by my own search: 56 of 56" in out and "CERT ALL HOLD  (T = 16)" in out; ok &= good
        print("set %s: %d words, at most %d for one class" % (name, sum(map(len, S.values())), max(map(len, S.values()))))
        print("\n".join("   " + re.sub(r"  +[\d.]+ s, peak.*", "", l) for l in out.split("\n")[1:] if l))      # line 1 compares two lists of classes; here there is one
print("all certificates of both sets hold" if ok else "NOT ALL HOLD"); sys.exit(not ok)
