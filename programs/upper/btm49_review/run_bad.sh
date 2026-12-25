#!/bin/zsh
# Full list of bad positions, in 8 restartable parts.  usage: run_bad.sh BIN DATADIR LOGDIR
set -u
BIN=$1; D=$2; L=$3
for K in 0 1 2 3 4 5 6 7; do
  [[ -s $L/bad_list_$K.log && -e $D/bad_$K.txt ]] && grep -q '^RESULT' $L/bad_list_$K.log && continue
  R_THREADS=${R_THREADS:-8} nice -n 15 $BIN list $D $D/bad_$K.txt $K 8 > $L/bad_list_$K.log 2>&1 || { echo "part $K failed"; exit 1; }
done
echo all parts done
