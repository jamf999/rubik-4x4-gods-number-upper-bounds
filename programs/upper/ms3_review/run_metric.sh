#!/bin/bash
# run_metric.sh <search binary> <log> <seconds to let others go first> <search arguments ...>
# waits for the machine, then runs (or resumes) one search under nice; the log is appended
B="$1"; LOG="$2"; W="$3"; shift 3
cd "$(dirname "$0")"
./waitslot.sh "$W" >> "$LOG"
echo "== $(date) search $*" >> "$LOG"
/usr/bin/time -l nice -n 5 "$B" "$@" >> "$LOG" 2>&1
echo "== $(date) exit code $?" >> "$LOG"
