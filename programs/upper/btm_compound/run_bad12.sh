#!/bin/sh
# run_bad12.sh BIN DIR [N] -- the full scan of bad12.cpp in N parts (default 50, about half a minute each on an M4).
# Restartable: finished parts are not repeated.  "touch DIR/stop" ends it after the current part.  Needs S2_DIR (folder of R_BTM_ext47_8.bin).
# Output: DIR/part_K.txt and .log, then DIR/bad_all.txt with all lines.
bin=$1; dir=$2; n=${3:-50}
mkdir -p "$dir" || exit 1
k=0
while [ $k -lt $n ]; do
  if [ -e "$dir/stop" ]; then echo "stopped before part $k"; exit 2; fi
  if [ ! -e "$dir/part_$k.txt" ]; then
    S2_THREADS=${S2_THREADS:-10} S2_CAP_GB=2 nice -n 10 "$bin" "$dir/part_$k.txt" $k $n > "$dir/part_$k.log" 2>&1 || { echo "part $k FAILED"; tail -3 "$dir/part_$k.log"; exit 1; }
  fi
  echo "part $k: $(tail -1 "$dir/part_$k.log")"
  k=$((k + 1))
done
cat "$dir"/part_*.txt > "$dir/bad_all.txt"
echo "all $n parts done: $(cat "$dir"/part_*.log | grep -c '^RESULT') results, $(wc -l < "$dir/bad_all.txt") bad pairings"
