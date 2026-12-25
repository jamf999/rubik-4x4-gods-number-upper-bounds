#!/bin/bash
# slot.sh -- waits until 40% of the memory is free, in 3 checks 4 s apart (macOS).  Only one program that needs more than 2 GB should run at a time.
ok=0
while true; do
  free=$(memory_pressure 2>/dev/null | awk '/free percentage/ {gsub("%","",$5); print int($5)}')
  if [ "${free:-0}" -ge 40 ]; then ok=$((ok+1)); else ok=0; fi
  [ $ok -ge 3 ] && { echo "slot free $(date +%T), ${free}% of memory free"; exit 0; }
  sleep 4
done
