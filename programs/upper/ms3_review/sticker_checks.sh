#!/bin/bash
# sticker_checks.sh <plain program> [check ...] -- repeats the checks of single states with the commands that made logs/sticker_<check>.log.
# The states are in logs/states.  Every result line must equal the one in the log, including the number of sequences tried.
# Without a check it prints the list.  THREADS (default 4) changes only the time.  At most 1.3 GB of memory.
P="$1"; shift
cd "$(dirname "$0")"
#     check                  metric b f  33  table size and options
LIST='sstm_deep              0 7 7 -  LG=26
sstm_deep15            0 7 8 -  LG=26
sstm_random            0 7 7 -  LG=26
obtm_deep              1 7 8 -  LG=26
obtm_deep16            1 7 9 -  LG=26
obtm_random            1 7 8 -  LG=26
btm_deep               2 7 7 -  LG=27
btm_deep15             2 7 7 -  LG=27 TURN=0
btm_random             2 7 7 -  LG=27
btm33_224_complete13   2 6 7 33 LG=24
btm33_224_within14     2 7 7 33 LG=27 BALL29=1'
[ $# = 0 ] && { echo "$LIST"; exit 0; }
bad=0
for c in "$@"; do
  read -r n m b f x o <<< "$(echo "$LIST" | grep "^$c ")"
  [ -z "$n" ] && { echo "$c: no such check"; bad=1; continue; }
  [ "$x" = "-" ] && x=
  T=$(mktemp)
  env THREADS="${THREADS:-4}" $o nice -n 5 "$P" dist "$m" "$b" "$f" "logs/states/$n.txt" $x > "$T"
  if [ "$(grep tried "$T")" = "$(grep tried "logs/sticker_$n.log")" ] && grep -q tried "$T"; then echo "$n: same as the log. $(grep "states: " "$T")"
  else echo "$n: DIFFERENT from the log"; bad=1; fi
  rm -f "$T"
done
exit $bad
