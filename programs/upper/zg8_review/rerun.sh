#!/bin/bash
# rerun.sh [step ...] -- the whole review again.  Steps in order (default: all):
#   build geom reach test prove table ida attack replay
# Input from the author: only the class file and the good table (compared, and used as the list of candidates).  Data: $CUBE_DATA/zg8_review.
# `prove` is the only long step (about 20 minutes on 8 threads, 1.8 GB); it waits until enough memory is free (runslot.sh) and can be stopped and resumed.
set -e
cd "$(dirname "$0")"
D="${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}"; W="$D/zg8_review"; mkdir -p "$W" logs
B="${ZR_BIN:-${TMPDIR:-/tmp}/zg8_review_bin}"; mkdir -p "$B"
CLS="$D/pilot_s2z_btm8/classes_BTM_ext47_all_8.txt"; GOOD="$D/pilot_s2z_btm8/good_BTM_ext47_8.bits"
MINE="$W/prove_covered.txt"
export ZR_BALL="$W/ball5.bin" ZR_REACH="$W/reach8.txt" ZR_THREADS="${ZR_THREADS:-4}"
N="nice -n 15"
steps="${*:-build geom reach test prove table ida attack replay}"
for s in $steps; do
  echo "== $s  $(date +%T)"
  case $s in
  build)
    clang++ -O2 -std=c++17 -w -o "$B/check_geom" check_geom.cpp
    for p in reach prove table ida attack solve; do clang++ -O3 -std=c++17 -mcpu=native -w -o "$B/$p" $p.cpp; done ;;
  geom) $N "$B/check_geom" "$W/up4_map.txt" | tee logs/check_geom.log ;;
  reach) $N "$B/reach" "$W/up4_map.txt" "$CLS" "$GOOD" "$W/reach8.txt" | tee logs/reach.log | tail -4 ;;
  test)
    (ZR_THREADS=2 $N "$B/prove" test 6 2 > logs/prove_test_1.log) & (ZR_THREADS=2 $N "$B/prove" test 6 3 > logs/prove_test_2.log) & wait
    ZR_THREADS=2 $N "$B/prove" compare x 27355 29876 21459 13958 13372 20038 30471 29890 > logs/prove_compare.log
    tail -qn 1 logs/prove_test_1.log logs/prove_test_2.log logs/prove_compare.log ;;
  prove)
    ZR_THREADS=8 ./runslot.sh logs/prove_covered.log "$B/prove" run "$W/up4_map.txt" "$CLS" "$W/reach8.txt" covered 0 1 "$MINE"
    $N "$B/prove" run "$W/up4_map.txt" "$CLS" "$W/reach8.txt" bad 0 1 "$W/prove_bad.txt" > logs/prove_bad.log
    $N "$B/prove" run "$W/up4_map.txt" "$CLS" "$W/reach8.txt" undecided 0 1 "$W/prove_undecided.txt" > logs/prove_undecided.log
    python3 lists.py "$CLS" "$MINE" "$W/prove_bad.txt" "$W/prove_undecided.txt" | tee logs/lists.log ;;
  table) $N "$B/table" "$MINE" "$W" 20000 4000 | tee logs/table.log ;;
  ida)
    (ZR_THREADS=2 $N "$B/ida" "$MINE" "$W/samples.txt" 0 20000 > logs/ida_random.log) & (ZR_THREADS=2 $N "$B/ida" "$MINE" "$W/samples.txt" 20000 4000 > logs/ida_deep.log) & wait
    $N "$B/ida" "$MINE" random 4000000 424242 > logs/ida_4million.log
    tail -qn 1 logs/ida_random.log logs/ida_deep.log logs/ida_4million.log ;;
  attack)
    $N "$B/attack" "$W/prove_bad.txt" 1 65 rand 200000 1 > logs/attack_bad.log
    (ZR_THREADS=2 $N "$B/attack" "$MINE" 0 300 low 60000 7 "$W/hard_low.txt" > logs/attack_low.log) & (ZR_THREADS=2 $N "$B/attack" "$MINE" 0 300 rand 60000 8 "$W/hard_rand.txt" > logs/attack_rand.log) & wait
    grep -h ATTACK logs/attack_*.log ;;
  replay)
    cat "$W/hard_low.txt" "$W/hard_rand.txt" > "$W/hard_all.txt"
    $N "$B/solve" x geometry "$W/geometry.txt"
    $N "$B/solve" "$MINE" random 1500 11 "$W/sol_random.txt" > logs/solve_random.log
    $N "$B/solve" "$MINE" deep "$W/samples.txt" 1500 12 "$W/sol_deep.txt" > logs/solve_deep.log
    $N "$B/solve" "$MINE" hard "$W/hard_all.txt" 600 13 "$W/sol_hard.txt" > logs/solve_hard.log
    python3 reachable.py > logs/reachable.log
    for k in random deep hard; do python3 replay.py "$W/geometry.txt" selftest "$W/sol_$k.txt" > logs/replay_$k.log & done; wait
    tail -qn 1 logs/replay_random.log logs/replay_deep.log logs/replay_hard.log ;;
  *) echo "unknown step $s"; exit 1 ;;
  esac
done
