#!/usr/bin/env python3
"""Builds the Lean project from a fresh copy of its source files, and measures time and memory.  Needs a Mac.

The copy lies in a temporary folder and uses the compiled Mathlib in ../lean/.lake/packages, so the finished build in ../lean is not
used.  This takes one to two minutes and is not part of run_all.sh.  "Own memory" is what the processes of the build hold
themselves, as Activity Monitor shows it.  The other number also counts the compiled files of Mathlib that are mapped into memory,
once for each process, although all processes share them."""
import ctypes, os, re, shutil, struct, subprocess, sys, tempfile, time
LEAN = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "lean")
if sys.platform != "darwin": sys.exit("this script needs a Mac")
lib = ctypes.CDLL("/usr/lib/libproc.dylib")

def memory(pid):
    b = ctypes.create_string_buffer(512)                      # struct rusage_info_v2: the resident size, then the footprint
    return (0, 0) if lib.proc_pid_rusage(pid, 2, b) else struct.unpack_from("QQ", b.raw, 64)

def family(pid):
    rows = [tuple(map(int, l.split())) for l in subprocess.run(["ps", "-Ao", "pid=,ppid="], capture_output=True, text=True).stdout.splitlines()]
    all_, new = set(), {pid}
    while new: all_ |= new; new = {a for a, b in rows if b in all_} - all_
    return all_

env = {**os.environ, "PATH": os.path.join(os.path.expanduser("~"), ".elan", "bin") + ":" + os.environ["PATH"]}
with tempfile.TemporaryDirectory() as d:
    copy = os.path.join(d, "lean"); shutil.copytree(LEAN, copy, ignore=shutil.ignore_patterns(".lake"))
    os.mkdir(os.path.join(copy, ".lake")); os.symlink(os.path.join(LEAN, ".lake", "packages"), os.path.join(copy, ".lake", "packages"))
    start = time.time(); own = mapped = 0
    with open(os.path.join(d, "log"), "w") as log: p = subprocess.Popen(["nice", "lake", "build"], cwd=copy, env=env, stdout=log, stderr=subprocess.STDOUT)
    while p.poll() is None:
        m = [memory(q) for q in family(p.pid)]
        own = max(own, sum(x[1] for x in m)); mapped = max(mapped, sum(x[0] for x in m)); time.sleep(0.2)
    seconds = time.time() - start; log = open(os.path.join(d, "log")).read()
print(f"clean build: {seconds:.0f} s; own memory of all processes {own / 1e9:.2f} GB, with mapped files {mapped / 1e9:.2f} GB; exit code {p.returncode}")
for m in re.finditer(r"'(Cube4\.(?:btm_le_49|obtm_le_54|sstm_le_51|btm_le_49_second))' depends on axioms: \[([^\]]*)\]", log): print(m[1] + ":", re.sub(r"\s+", " ", m[2]))
bad = p.returncode or "error" in log or "warning" in log
print("the build failed or gave a warning:\n" + log[-3000:] if bad else "no errors and no warnings"); sys.exit(bool(bad))
