#!/bin/bash
# run_replays.sh [part...] -- parts: solve raw p12 tenth (all, if none is given)
#   solve  complete solutions of real positions and their replay in Python        raw    stage 1' distances of random states without tables
#   p12    p12 distances of the 15,965 classes, number of candidate classes       tenth  every tenth depth-9 class again
cd "$(dirname "$0")"
O="${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}/sstm51_review"; B="$O/bin"; RC="$CUBE_DATA/sstm51_scan/rc16"; export T51_THREADS=${T51_THREADS:-8}
for part in ${@:-solve raw p12 tenth}; do
echo "== $(date +%T) $part"
./slot.sh
case $part in
solve)
  nice "$B/solve" "$O/up4map.txt" "$O/z9_claim.txt" "$O/wing12.bin" "$O/solutions.txt" 200 60 200 2026 extra56_words.txt "$RC"/chunk_a?.certs_sample*_seed2026.txt > logs/solve.log 2>&1; echo "exit $?"; tail -9 logs/solve.log
  python3 replay.py "$O/solutions.txt" "$O/unc_min.txt" > logs/replay.log 2>&1; echo "exit $?"
  python3 replay.py "$O/solutions.txt" "$O/unc_min.txt" corrupt >> logs/replay.log 2>&1; echo "exit $?"; cat logs/replay.log ;;
raw)
  nice "$B/rawcheck" "@$O/z9_claim.txt" 2 "$O/layers_z9.txt.sample" 3000 7 > logs/rawcheck_z9.log 2>&1; echo "exit $?"; tail -2 logs/rawcheck_z9.log
  nice "$B/rawcheck" p12 5 "$O/layers_p12.txt.sample" 4000 10 > logs/rawcheck_p12.log 2>&1; echo "exit $?"; tail -2 logs/rawcheck_p12.log ;;
p12)
  nice "$B/scan" layers p12 "$O/layers_p12b.txt" "$O/unc_full.txt" > logs/dist_p12.log 2>&1; echo "exit $?"
  awk '{c[$5]++} END{for(d in c) print "classes at p12 distance " d ": " c[d]}' "$O/layers_p12b.txt.sample" | sort | tee -a logs/dist_p12.log
  nice "$B/scan" cover p12:9 "$O/unc_p12.txt" > logs/cover_p12.log 2>&1; echo "exit $?"; grep "not covered with pair a:" logs/cover_p12.log ;;
tenth)
  awk 'NR%10==3' "$O/z9_weakest.txt" > "$O/z9_tenth.txt"; rm -f "$O/z9_tenth_verdicts.txt"
  nice "$B/zcol" prove 9 "$O/z9_tenth.txt" "$O/z9_tenth_verdicts.txt" > logs/z9_tenth.log 2>&1; echo "exit $?"; tail -1 logs/z9_tenth.log ;;
esac
done
echo "REPLAYS DONE $(date +%T)"
