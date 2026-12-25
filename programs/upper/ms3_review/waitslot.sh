#!/bin/bash
# waitslot.sh [seconds] -- waits until half of the memory is free, in 3 checks 5 s apart (macOS).  Several programs of this repository need 2 to 7 GB
# of memory, so only one of them should run at a time.  The optional number is a pause before the first check.
sleep "${1:-0}"
ok=0
while true; do
  free=$(memory_pressure | awk '/free percentage/ {gsub("%","",$5); print int($5)}')
  if [ "${free:-0}" -ge 50 ]; then ok=$((ok+1)); else ok=0; fi
  [ $ok -ge 3 ] && { echo "slot free at $(date +%T), ${free}% of memory free"; exit 0; }
  sleep 5
done
