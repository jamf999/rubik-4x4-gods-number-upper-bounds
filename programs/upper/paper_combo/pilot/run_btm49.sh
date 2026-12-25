#!/bin/bash
# run_btm49.sh -- the first programs for the stages 1 and 2 in BTM (Computations 6.1 and 6.2 of the paper): about 45 minutes, at most 5.7 GB of
# memory, 10 GB of disk.
#   CUBE_DATA=FOLDER ./run_btm49.sh
# The commands and settings are those of the runs in logs/.  They were run one by one; the script as a whole was not run.  New logs go to $OUT
# (default $CUBE_DATA/logs), never over the logs of the repository.
# Steps 1 and 2 are skipped if the list of classes exists.  The column test stops after a fixed time, so a new run decides slightly different
# classes; to continue with the list that the paper uses, copy it first:   cp -R ../../../data/pilot_s2z_btm8 "$CUBE_DATA/"
set -e -o pipefail
cd "$(dirname "$0")"
D="${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}"; L="${OUT:-$D/logs}"; B="${TMPDIR:-/tmp}/cube_bin"
S="$D/pilot_s2z_btm8"; R="$S/R_BTM_ext47_all_8.bin"; C="$S/classes_BTM_ext47_all_8.txt"; G="$S/good_BTM_ext47_8.bits"; T="$D/stage1p_btm_zg8"
mkdir -p "$B" "$L" "$S"
export S2_ALLFB=1 S2_DIR="$S" S2_THREADS=6 S2_CAP_GB=6.5 M12_THREADS=6
run() { local n=$1; shift; echo "== $(date +%T) $n"; nice -n 10 "$@" > "$L/$n.log" 2>&1 || { tail -3 "$L/$n.log"; echo "FAILED: see $L/$n.log"; exit 1; }; tail -1 "$L/$n.log" | cut -c1-200; }
for p in ../../merge12/stage2z coverz_desc colgood s1p_metric; do clang++ -O3 -std=c++17 -mcpu=native -w -o "$B/$(basename $p)" $p.cpp; done

if [ ! -s "$C" ]; then
  if [ ! -s "$R" ]; then      # 1. all pairs (wing set, column) within 8 moves: 72 s, 5.7 GB.  stage2z goes on after distance 8, so it is stopped when the table is saved
    echo "== $(date +%T) s2z_btm_all8"
    S2_SAVE="8 8" nice -n 10 "$B/stage2z" 2 ext47 > "$L/s2z_btm_all8.log" 2>&1 & p=$!
    until [ -s "$R" ] || ! kill -0 $p 2>/dev/null; do sleep 2; done
    kill $p 2>/dev/null || true; wait $p 2>/dev/null || true
    [ -s "$R" ] || { tail -3 "$L/s2z_btm_all8.log"; echo "FAILED: no table"; exit 1; }
  fi
  run coverz_desc_btm_8 env S2_NODES=2e7 S2_SECONDS=2400 "$B/coverz_desc" 2 ext47 8 "$C.part"      # 2. which columns are good: 40 min, 4.9 GB
  mv "$C.part" "$C"
fi
run colgood_btm_8 "$B/colgood" 2 ext47 "$C" "$G" 0                                                  # 3. the good columns as a bit table: 1 s
export S1P_DIR="$T" S1P_GOOD="$G"                                                                   # 4. stage 1: distances to the good columns
run unittest_BTM_zg8 "$B/s1p_metric" BTM zg unittest
run rawcheck_BTM_zg8_1 env M12_MEMCAP=4000000000 "$B/s1p_metric" BTM zg rawcheck 1
run build_BTM_zg8 env M12_MEMCAP=6500000000 S1P_SNAP=6 "$B/s1p_metric" BTM zg build                 # 75 s, 3.2 GB; the largest distance must be 7
run verify_BTM_zg8 env M12_MEMCAP=4000000000 "$B/s1p_metric" BTM zg verify 2000 50 6                # random states without the table
grep "% of raw states" "$L/build_BTM_zg8.log"
echo "== $(date +%T) done; the recheck reads only $C and $G, so $R and $T can be deleted"
