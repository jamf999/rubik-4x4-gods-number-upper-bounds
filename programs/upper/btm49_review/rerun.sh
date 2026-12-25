#!/bin/zsh
# Repeats the review.   usage: ./rerun.sh WORKDIR [step ...]        WORKDIR needs 10 GB of free disk; logs go to WORKDIR/logs
# Times on an Apple M4 (10 cores, 16 GB) next to other jobs.  Steps marked H are heavy: never two heavy jobs at once.
#   build     10 s
#   geo        1 s   point 1: geometry against ../up4.h, which regrips keep the space of stage 3
#   s2         3 min 1.4 GB   stage 2 table from scratch, layers against ../merge12/logs; 600 random spot checks
#   badtest   15 s   the enumerator against brute force and planted pairings
#   bad     H 15 min 1.1 GB   point 3: all 15,056 cases, 8 restartable parts
#   compare   20 s   point 3: my list against the author's, exactly; symmetry checked from the definition
#   cover      1 min 1.0 GB   extra: stage 2 needs at most 9
#   s3test     1 s   the stage 3 code against plain code
#   balls   H  1 min 6.5 GB   stage 3: balls up to 9 (29 moves) and 10 (33 moves); 5.9 GB of disk
#   nest       1 min 1.4 GB   k more moves from a small ball give the large one
#   old15     10 s   1.2 GB   point 2: the 224 old depth-15 states, solved and replayed
#   cert    H  8 min 5.8 GB   point 4: all certificates
#   negative   1 s   spoiled certificates are refused (after cert)
#   examples   2 min 1.2 GB   point 5: complete cubes, solved and replayed
#   sample  H  1 min 5.8 GB   extra: 60,000 random groups against the author's list of depth-14 states
#   quick      1 s   only the replays of the solutions saved in data/ (needs nothing else)
set -eu
set -o pipefail
cd "${0:A:h}"
[[ $# -ge 1 ]] || { sed -n 2,22p "$0"; exit 1; }
D=$1; shift
A="${CUBE_DATA:-}/btmc_depth14"   # the lists of the first programs (see DATA.md); the steps geo, s2, badtest, bad, cover, s3test, balls, nest, old15 and quick do not need them
L=$D/logs; B=$D/bin
mkdir -p $D $L $B
N=(nice -n 15)
unzip_() { [[ -s $D/$1.txt ]] || : "${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}"; [[ -s $D/$1.txt ]] || gunzip -c "$A/$1.txt.gz" > $D/$1.txt; }

s_build() {
  local all=(s2 bad s3 cert examples author geo_check)
  for p in $all; do rm -f $B/$p; clang++ -O3 -std=c++17 -mcpu=native -Wall -o $B/$p $p.cpp & done; wait
  for p in $all; do [[ -x $B/$p ]]; done
}
s_geo() { $B/geo_check | tee $L/geo_check.log | tail -1; }
s_s2() {
  $N $B/s2 table $D > $L/s2_table.log; tail -1 $L/s2_table.log
  $N $B/s2 spot $D 300 1 > $L/s2_spot_a.log; $N $B/s2 spot $D 300 2 > $L/s2_spot_b.log; tail -qn 1 $L/s2_spot_?.log
}
s_badtest() { for p in small 14 16 planted; do $N $B/bad test $p > $L/bad_test_$p.log & done; wait; tail -qn 1 $L/bad_test_*.log; }
s_bad() { ./run_bad.sh $B/bad $D $L; tail -qn 1 $L/bad_list_?.log; }
s_compare() {
  unzip_ bad_all; python3 -I compare_bad.py $D/bad_all.txt $D/bad_[0-7].txt | tee $L/compare_bad.log
  cat $D/bad_[0-7].txt > $D/bad_mine.txt; $N $B/bad sym $D $D/bad_mine.txt 20000 1 | tee $L/bad_sym.log | tail -1
}
s_cover() { $N $B/bad cover $D 9 | tee $L/bad_cover_9.log | tail -1; }
s_s3test() { for m in 29 33; do $N $B/s3 test $m > $L/s3_test_$m.log & done; wait; tail -qn 1 $L/s3_test_*.log; }
s_balls() { $N $B/s3 build $D 29 9 9 > $L/s3_build_29.log; $N $B/s3 build $D 33 10 9 10 > $L/s3_build_33.log; grep -h '^depth\|RESULT' $L/s3_build_*.log; }
s_nest() { for m in 29 33; do $N $B/s3 nest $D $m 9 20000 > $L/s3_nest_$m.log; tail -1 $L/s3_nest_$m.log; done; }
s_old15() {
  $N $B/s3 old15 $D $D/old15.txt > $L/s3_old15.log; $N $B/s3 solve $D 33 9 5 $D/old15.txt $D/old15_solved.txt > $L/s3_solve_old15.log
  tail -qn 1 $L/s3_old15.log $L/s3_solve_old15.log; python3 -I replay.py states $D/old15_solved.txt 14 | tee $L/replay_old15.log
}
s_cert() {
  unzip_ cert_all
  $N $B/cert prep $D/cert_all.txt $D/groups.key $D/bad_[0-7].txt | tee $L/cert_prep.log | tail -1
  $N $B/s3 groups $D 33 10 3 $D/groups.key $D/groups.bits > $L/s3_groups.log; tail -1 $L/s3_groups.log
  $N $B/cert union $D/cert_all.txt $D/groups.key $D/groups.bits | tee $L/cert_union.log | tail -5
}
s_negative() { unzip_ cert_all; python3 -I negative.py $B/cert $D/cert_all.txt $D/groups.key $D/groups.bits $D | tee $L/negative.log | tail -1; }
solve_() {  # name, more moves than 9, options of the replay
  local x=$1 k=$2; shift 2
  awk -F'|' '{print $4}' $D/ex_$x.txt > $D/st_$x.txt
  $N $B/s3 solve $D 33 9 $k $D/st_$x.txt $D/sol_$x.txt > $L/s3_solve_$x.log
  python3 -I replay.py full $D/ex_$x.txt $D/sol_$x.txt "$@" | tee $L/replay_$x.log | tail -1
}
s_examples() {
  unzip_ cert_all
  python3 -I replay.py self | tee $L/replay_self.log | tail -1
  $B/examples dist | tee $L/stage1_dist.log | tail -1
  $N $B/cert pick $D/cert_all.txt ${CUBES:-2000} 20261224 $D/picks.txt | tail -1
  $N $B/examples bad $D/picks.txt 5 $D/ex_bad.txt | tee $L/examples_bad.log | tail -1
  $N $B/examples seven $D 60 7 $D/ex_seven.txt | tee $L/examples_seven.log | tail -1
  $N $B/examples random $D 60 11 $D/ex_random.txt | tee $L/examples_random.log | tail -1
  solve_ bad 4 --most3 13 --cost12 16 --exact1 7
  solve_ seven 5 --most3 14 --cost12 15 --exact1 7
  solve_ random 5 --most3 14 --cost12 15
}
s_sample() {
  : "${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}"
  $B/s3 sample $D 33 10 3 60000 2 $D/sample_b.key
  $N $B/s3 groups $D 33 10 3 $D/sample_b.key $D/sample_b.bits | tail -1 | tee $L/s3_sample_b.log
  $N $B/author $D/sample_b.key $D/sample_b.bits $A | tee $L/author_b.log | tail -1
}
s_quick() {
  python3 -I replay.py self | tail -1
  python3 -I replay.py states data/old15_solved.txt 14
  python3 -I replay.py full data/examples_bad.txt data/solved_bad.txt --most3 13 --cost12 16 --exact1 7 | tail -1
  python3 -I replay.py full data/examples_seven.txt data/solved_seven.txt --most3 14 --cost12 15 --exact1 7 | tail -1
  python3 -I replay.py full data/examples_random.txt data/solved_random.txt --most3 14 --cost12 15 | tail -1
}
(( $# )) || set -- build geo s2 badtest bad compare cover s3test balls nest old15 cert negative examples sample
for s in "$@"; do echo "== $s"; s_$s; done
