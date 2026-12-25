#!/bin/bash
# Runs all checks and writes their results to output/.  Parts that do not depend on each other run side by side.
# Takes about one minute on an Apple M4.  Needs Python 3 with NumPy, and for lean_axioms.py a finished `lake build` in ../lean.
# extra_certificates.py compiles two programs that run only on a Mac; elsewhere it is left out.  Not part of this script:
# two_routes.py, which needs large data files, and lean_build.py, which builds the Lean project again.
cd "$(dirname "$0")" || exit 1
mkdir -p output
export PYTHONDONTWRITEBYTECODE=1
failed=0; pids=(); names=(); times=$(mktemp -d); trap 'rm -rf "$times"' EXIT
start() {                     # start OUTPUT COMMAND...
  local out="output/$1"; shift
  ( s=$SECONDS; "$@" > "$out" 2>&1; r=$?; echo $((SECONDS - s)) > "$times/$(basename "$out")"; exit $r ) &
  pids+=($!); names+=("$out")
}
finish() {                    # wait for everything that was started
  local i
  for i in "${!pids[@]}"; do
    if wait "${pids[$i]}"; then r=passed; else r=FAILED; failed=1; fi
    echo "$r  ${names[$i]}  ($(cat "$times/$(basename "${names[$i]}")") s)"
  done
  pids=(); names=()
}
generated() {                 # the lists of files, and the files and figures that scripts write, are up to date
  python3 ../scripts/manifest.py --check && python3 ../scripts/gen_tables.py --check &&
  python3 ../scripts/figure_cube.py --check && python3 ../scripts/example.py --check
}
for part in stage3a stage3b stage1 stage2 columns; do start lean_layers_$part.txt python3 lean_layers.py $part; done
start solutions.txt           python3 solutions.py
start small_facts_facts.txt   python3 small_facts.py facts
start small_facts_classes.txt python3 small_facts.py classes
start cube3_order.txt         python3 cube3_order.py
start lean_axioms.txt         python3 lean_axioms.py
start published_counts.txt    python3 published_counts.py
start lee_words.txt           python3 lee_words.py
start generated.txt           generated
if [ "$(uname)" = Darwin ]; then start extra_certificates.txt python3 extra_certificates.py; else echo "left out: extra_certificates.py"; fi
finish
# These two read the results of the others.
start paper_numbers.txt       python3 paper_numbers.py
start paths.txt               python3 paths.py
finish
exit $failed
