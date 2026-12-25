#!/bin/zsh
# Reruns the review.   zsh run_all.sh [WORKDIR]            everything: about 20 minutes on 6 free threads
#                      QUICK=1 zsh run_all.sh [WORKDIR]    all steps, but only samples of the long ones: about 5 minutes; logs in WORKDIR/logs
# WORKDIR (default $TMPDIR/obtm54_review) gets the binaries and 2 GB of tables; otherwise only ./logs is written (not in quick mode).
# The author's saved lists are read from $CUBE_DATA/stage1p_obtm (only to compare).  Every program aborts itself above 2 GB; the
# table build (1.9 GB) runs alone, the other steps two or three at a time.
set -e -o pipefail
cd "${0:a:h}"
W=${1:-${TMPDIR:-/tmp}/obtm54_review}
D="${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}/stage1p_obtm"
B=$W/bin
L=${QUICK:+$W/}logs
mkdir -p $B $W/data $L
export RV_DATA=$W/data RV_DCACHE=$W/data/famD.bin RV_LOGS=$L
for x in geomcheck symcheck b7 s1p classes cert members route st3; do
  clang++ -O3 -std=c++17 -mcpu=native -Wall -Wno-unused-function -o $B/$x $x.cpp &
done
wait
# run NAME THREADS COMMAND...   output to the log NAME.log; "FAILED" and a non-zero status if the command fails
run() { local n=$1 t=$2; shift 2; if RV_THREADS=$t nice -n 10 "$@" > $L/$n.log 2>&1; then echo "$n ok"; else echo "$n FAILED"; tail -3 $L/$n.log; return 1; fi; }
all() { local p r=0; for p in $@; do wait $p || r=1; done; return $r; }

echo "1. geometry, class count, families"
run geomcheck 2 $B/geomcheck $W/data/up4map.txt
run burnside 1 python3 burnside.py
run b7_sizes 6 $B/b7 sizes
run symcheck 4 $B/symcheck

echo "2. stage 1' table"
run s1p_rows 6 $B/s1p rows
run s1p_build 6 $B/s1p build
run s1p_walk 3 $B/s1p walk 200000 1 & a=$!
run classes 3 $B/classes compare "$D/layer_12.bin" "$D/uncovered.txt" & b=$!
all $a $b

echo "3. certificates: the author's 764, then own ones for the 17,470 classes at distance 12"
c=(0 4400 8800 13200 17470); e=($c[2,5]); [[ -n $QUICK ]] && e=(100 4500 8900 13300)
run cert_author 6 $B/cert author "$D/certs_uncovered.txt" "$D/uncovered.txt" $W/data/up4map.txt
( run cert_own_1 3 $B/cert own $W/data/deepest.txt $c[1] $e[1] && run cert_own_2 3 $B/cert own $W/data/deepest.txt $c[2] $e[2] ) & a=$!
( run cert_own_3 3 $B/cert own $W/data/deepest.txt $c[3] $e[3] && run cert_own_4 3 $B/cert own $W/data/deepest.txt $c[4] $e[4] ) & b=$!
all $a $b
grep -h "OWN CERT" $L/cert_own_?.log

echo "4. B_7 = empty, controls and tests"
run b7_even6_control 3 $B/b7 search 6 even & a=$!
run b7_odd7_control 3 $B/b7 search 7 odd & b=$!
all $a $b
if [[ -n $QUICK ]]; then
  run members 3 $B/members 60 2 & a=$!
  run b7_even7 3 $B/b7 search 7 even 5 6 & b=$!        # one of the six different sets
  all $a $b
else
  run b7_test 1 $B/b7 test & a=$!
  run members 2 $B/members 400 2 & b=$!
  run b7_even7 3 $B/b7 search 7 even & c=$!
  all $a $b $c
  run b7_common7 6 $B/b7 search 7 common
fi
grep -h RESULT $L/b7_*.log

echo "5. replays on the sticker model"
run replay_selftest 1 python3 replay.py selftest
rp() { run replay_${1/:/_} 3 python3 replay.py run $B/route $B/st3 $W/data $1 $2 $3; }
if [[ -n $QUICK ]]; then
  rp random 3 1 & a=$!
  rp deepopen:certA 3 2 & b=$!
else
  ( rp random 8 21 && rp scramble 4 29 && rp force:paperB 4 24 && rp force:switchB 4 27 && rp hard7 6 31 ) & a=$!
  ( rp deep 10 23 && rp deep:certA 6 26 && rp deepopen:certA 8 30 && rp force:paperC 4 25 && rp force:switchC 4 28 && rp deepopen 8 22 ) & b=$!
fi
all $a $b
grep -h "positions replayed" $L/replay_*.log
# larger samples up to the stage 3 start only
hd() { run handoff_$1 1 python3 replay.py run $B/route - $W/data $2 $3 $4; }
n=${QUICK:+20}
hd random random ${n:-250} 51 & a=$!
hd deep_certA_1 deep:certA ${n:-250} 52 & b=$!
hd deep_certA_2 deep:certA ${n:-250} 53 & c=$!
all $a $b $c
hd deep deep ${n:-120} 54
grep -h "together at most" $L/handoff_*.log
echo "ALL STEPS PASSED.  Remove the tables with:  rm -r $W"
