#!/bin/bash
# runslot.sh LOG COMMAND ... -- waits with ../ms3_review/waitslot.sh until enough memory is free, then runs the command with low priority and appends
# its output to LOG.
LOG="$1"; shift
HERE="$(cd "$(dirname "$0")" && pwd)"
"$HERE/../ms3_review/waitslot.sh" 0 >> "$LOG"
echo "== $(date) start: $*" >> "$LOG"
nice -n 10 "$@" >> "$LOG" 2>&1; R=$?
echo "== $(date) exit code $R" >> "$LOG"
exit $R
