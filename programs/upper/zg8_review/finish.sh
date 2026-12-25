#!/bin/bash
# finish.sh -- the follow-up again: 200 replayed positions from the start of merged stage 3 to a solved cube, checked on stickers.
#   ./finish.sh          tests, the 200 positions, sticker check (about a minute, light: at most 3 programs side by side, 2 threads and under 1 GB each)
#   ./finish.sh all      the same for all 3,600 replays (some minutes)
#   ./finish.sh check    only the sticker check, on finish_solutions.txt (needs nothing but Python; 5 seconds)
# Needs sol_random.txt, sol_deep.txt, sol_hard.txt and geometry.txt from ./rerun.sh in the data folder.
set -e
cd "$(dirname "$0")"
D="${CUBE_DATA:-}/zg8_review"
export ZR_PDIST="$D/pairdist.bin" ZR_THREADS="${ZR_THREADS:-2}"
# the coordinates of the place numbers are a few lines of text; the check works without the data folder if they are here
GEO="$D/geometry.txt"; [ -f "$GEO" ] || GEO=finish_geometry.txt
if [ "$1" = check ]; then python3 -B finish_replay.py "$GEO" finish_solutions.txt; python3 -B finish_grid.py finish_plain.txt; exit; fi
: "${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}"
T="$(mktemp -d)"
clang++ -O3 -std=c++17 -mcpu=native -Wall -Wextra -Wno-unused-function -o "$T/finish" finish.cpp
run() { nice -n 10 "$T/finish" "$@"; }
# the 200, by a fixed rule: the first 100 random ones; the 4 with 7 + 8 and the first 56 others of the deep ones; the first 40 hard ones with a stage 2 of 8
head -100 "$D/sol_random.txt" > "$T/in_random"
awk -F'|' '{split($8,a," ")} a[1]+a[2]==15' "$D/sol_deep.txt" > "$T/in_deep"
awk -F'|' '{split($8,a," ")} a[1]+a[2]!=15 && n++<56' "$D/sol_deep.txt" >> "$T/in_deep"
awk -F'|' '{split($8,a," ")} a[2]==8 && n++<40' "$D/sol_hard.txt" > "$T/in_hard"
if [ "$1" = all ]; then for k in random deep hard; do cp "$D/sol_$k.txt" "$T/in_$k"; done; fi
run test layers                    # writes the table of pairings (120 MB) if it is not there yet
P=()
run test cube & P+=($!)
run test random & P+=($!)
for p in "${P[@]}"; do wait "$p"; done
P=()
for k in random deep hard; do run run "$T/in_$k" "$T/out_$k" 20000000000 3000000000 > "$T/log_$k" & P+=($!); done
for p in "${P[@]}"; do wait "$p"; done
cat "$T"/log_*
if [ "$1" = all ]; then
  for k in random deep hard; do split -l 300 "$T/out_$k" "$T/part_${k}_"; done
  ls "$T"/part_* | nice xargs -P 5 -I{} sh -c 'python3 -B finish_replay.py "$1" "$2" "$2.plain" > "$2.chk"' sh "$GEO" {}
  cat "$T"/part_*.chk
  cat "$T"/part_*.plain > "$T/plain_all"
  python3 -B finish_grid.py "$T/plain_all"
else
  cat "$T/out_random" "$T/out_deep" "$T/out_hard" > "$T/finish_solutions.txt"
  python3 -B finish_replay.py "$GEO" "$T/finish_solutions.txt" "$T/finish_plain.txt"
  python3 -B finish_grid.py "$T/finish_plain.txt"
  cmp "$T/finish_solutions.txt" finish_solutions.txt && cmp "$T/finish_plain.txt" finish_plain.txt && echo "same solutions as in this folder"
fi
rm -r "$T"
