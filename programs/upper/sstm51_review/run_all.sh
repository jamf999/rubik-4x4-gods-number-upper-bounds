#!/bin/bash
# run_all.sh -- the whole review from the sources: about 1.5 hours on 8 threads of an M4 (10 cores), at most 3.9 GB, about 0.5 GB of disk.
# The steps were run one by one with these commands; the script as a whole was not run in one go.
# It reads the authors' files as claims only: the depth-9 and depth-10 good lists, and the words of their certificates (DATA.md says how to make them).
set -e -o pipefail
cd "$(dirname "$0")"
O="${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}/sstm51_review"; B="$O/bin"; PILOT="$CUBE_DATA"; export T51_THREADS=${T51_THREADS:-8}
mkdir -p "$B" logs
for p in geotest pairs_test zcol scan rawcheck cert solvetest attack solve cross; do clang++ -O3 -march=native -std=c++17 -Wall -Wno-format -Wno-unused-function $p.cpp -o "$B/$p"; done
echo "== 1. geometry, numbering, hand-off to merged stage 3"
"$B/geotest" "$O/up4map.txt" | tee logs/geotest.log | tail -1
echo "== 2. the search for bad pairings against brute force"
nice "$B/pairs_test" | tee logs/pairs_test.log | tail -1
echo "== 3. columns"
"$B/zcol" read "$O/up4map.txt" "$PILOT/pilot_s2z_sstm9/good_SSTM_ext_9.bits" "$O/z9_claim.txt" | tee logs/z9_read.log | tail -1
"$B/zcol" read "$O/up4map.txt" "$PILOT/pilot_s2z_sstm/good_SSTM_ext_10.bits" "$O/z10_claim.txt" | tee logs/z10_read.log | tail -1
nice "$B/zcol" shares 9 "$O/shares9.txt" | tee logs/shares9.log | tail -1
awk 'NR==FNR{c[$1]=1;next} ($1 in c){print $1,$2}' "$O/z9_claim.txt" "$O/shares9.txt" > "$O/z9_todo.txt"
sort -k2,2n "$O/z9_todo.txt" > "$O/z9_weakest.txt"
sort -k2,2nr -k1,1n "$O/shares9.txt" | head -7912 | awk 'NR==FNR{c[$1]=1;next} !($1 in c)' "$O/z9_claim.txt" - > "$O/z9_unclaimed.txt"
rm -f "$O/z9_verdicts.txt" "$O/z9_unclaimed_verdicts.txt"
./slot.sh; nice "$B/zcol" prove 9 "$O/z9_todo.txt" "$O/z9_verdicts.txt" > logs/z9_prove.log; tail -1 logs/z9_prove.log
nice "$B/zcol" prove 9 "$O/z9_unclaimed.txt" "$O/z9_unclaimed_verdicts.txt" 200000000 > logs/z9_unclaimed.log; tail -1 logs/z9_unclaimed.log
awk '$3=="bad"{print $1}' "$O/z9_unclaimed_verdicts.txt" > "$O/z9_bad.txt"
nice "$B/attack" "$O/z9_bad.txt" 220 200 2 "$O/attack_control.txt" | tee logs/attack_control.log
nice "$B/attack" "$O/z9_weakest.txt" 1000 60 2 "$O/attack_z9.txt" | tee logs/attack_z9.log
sort -k2,2n "$O/attack_z9.txt" | head -40 > "$O/tight40.txt"
nice "$B/attack" "$O/tight40.txt" 40 1500 3 "$O/attack_tight.txt" | tee logs/attack_tight.log
(cut -d' ' -f1 "$O/tight40.txt"; awk 'NR%7==1' "$O/z9_bad.txt" | head -30) > "$O/cross_list.txt"
nice "$B/zcol" dump 9 "$O/cross_list.txt" "$O/cross_dump.bin" > /dev/null; nice "$B/cross" "$O/cross_dump.bin" > "$O/cross_verdicts.txt"; rm "$O/cross_dump.bin"
python3 cross_compare.py | tee logs/cross.log
echo "== 4. stage 1' and the uncovered classes"
./run_scans.sh | tee logs/run_scans.log
nice "$B/rawcheck" p12 5 "$O/unc_nop12.txt" classes 9 | tee logs/nop12_check.log | tail -1
python3 compare.py | tee logs/compare.log
echo "== 5. family lemma and certificates"
nice "$B/cert" lemma | tee logs/lemma.log | tail -1
./run_certs.sh | tee logs/run_certs.log
echo "== 6. solvers, replays and distances without tables"
nice "$B/solvetest" "$O/wing12.bin" 2000 | tee logs/solvetest.log | tail -2
for s in 1 2; do nice "$B/solvetest" "$O/wing12.bin" 10000 $s > logs/solvetest_dist$s.log; tail -1 logs/solvetest_dist$s.log; done
nice "$B/scan" cover p12:0 "$O/unc_none.txt" > logs/classes_total.log; grep "not covered with pair a:" logs/classes_total.log   # all classes but the 4 at distance 0
./run_replays.sh | tee logs/run_replays.log
echo "ALL DONE $(date +%T)"
