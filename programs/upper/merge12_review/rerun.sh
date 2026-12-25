#!/bin/bash
# rerun.sh WORKDIR [step ...]     the checks of this folder; logs go to logs/ (overwritten).  Steps, in order (default: all):
#   build s1 plain bfs-sstm bfs-btm labels
# WORKDIR gets binaries and tables: 10 GB of layer files at a time (removed by the programs) and 1.7 GB of column files (delete them afterwards).
# Memory: at most 2 GB of own memory per program (caps inside them).  Only the bfs steps map 5 GB files; run nothing else that is heavy next to them.
W=${1:?work folder}; shift; cd "$(dirname "$0")" && mkdir -p "$W/bin" "$W/lay" logs || exit 1; B=$W/bin; L=$W/lay; N="nice -n 10"; STEPS=${*:-build s1 plain bfs-sstm bfs-btm labels}
die() { echo "FAILED: $*"; exit 1; }
for s in $STEPS; do echo "== $s $(date +%H:%M:%S)"; case $s in
build)    python3 geo.py > logs/geo.log || die geo; for x in s1rule layers labels pos; do clang++ -O3 -std=c++17 -mcpu=native -w -o "$B/$x" $x.cpp || die build $x; done; $N "$B/labels" test > logs/labels_selftest.log || die self-test;;
s1)       $N "$B/s1rule" 2 p12 > logs/s1_btm_p12.log || die s1; grep -h RESULT logs/s1_btm_p12.log;;
plain)    { $N "$B/pos" 0 0 layers 5 && $N "$B/pos" 2 0 layers 5 && $N "$B/pos" 2 1 layers 5 && $N "$B/layers" 0 43 "$L" stop=5 && $N "$B/layers" 2 43 "$L" stop=5 && $N "$B/layers" 2 47 "$L" stop=5; } > logs/first_layers.log || die plain;;      # search without symmetry against the big one
bfs-sstm) $N "$B/layers" 0 43 "$L" > logs/layers_sstm43.log || die sstm; tail -1 logs/layers_sstm43.log;;
bfs-btm)  $N "$B/layers" 2 47 "$L" cols=8,9 > logs/layers_btm47.log || die btm; tail -1 logs/layers_btm47.log;;
labels)   $N "$B/labels" 2 47 "$L" p12 9 > logs/labels_btm47_p12_9.log || die labels
          PLANT=1 $N "$B/labels" 2 47 "$L" p12 9 > logs/labels_plant_btm47_9.log || die plant
          $N "$B/labels" 2 47 "$L" p12 8 max=5 > logs/labels_btm47_p12_8.log || die depth 8; grep "classes tested" logs/labels_btm47_*.log logs/labels_plant_btm47_9.log;;
*) die "unknown step $s";; esac; done; echo "== done $(date +%H:%M:%S)"
