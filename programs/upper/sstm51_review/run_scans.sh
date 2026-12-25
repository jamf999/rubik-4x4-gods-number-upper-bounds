#!/bin/bash
# run_scans.sh -- the exact scans, one after another (each 2.0 GB); every run waits for a free slot.
cd "$(dirname "$0")"
O="${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}/sstm51_review"; B="$O/bin"; export T51_THREADS=${T51_THREADS:-8}
r() { local log=$1; shift; ./slot.sh; echo "== $(date +%T) $*"; nice "$B/scan" "$@" > "logs/$log.log" 2>&1; echo "exit $?  $(tail -2 "logs/$log.log" | tr '\n' ' ')"; }
Z9="@$O/z9_claim.txt"; Z10="@$O/z10_claim.txt"
r cover_min   cover "p12:9,$Z9:7" "$O/unc_min.txt" 200000 1
r cover_full  cover "p12:9,zeta:5,$Z10:6,$Z9:7" "$O/unc_full.txt" 200000 1
r layers_z9   layers "$Z9" "$O/layers_z9.txt" 200000 1
r layers_p12  layers p12 "$O/layers_p12.txt" 200000 1
r layers_z10  layers "$Z10" "$O/layers_z10.txt" 200000 1
r layers_zeta layers zeta "$O/layers_zeta.txt" 200000 1
r cover_no10  cover "p12:9,zeta:5,$Z9:7" "$O/unc_no10.txt"
r cover_nop12 cover "zeta:5,$Z10:6,$Z9:7" "$O/unc_nop12.txt"
r cover_no9   cover "p12:9,zeta:5,$Z10:6" "$O/unc_no9.txt"
echo "SCANS DONE $(date +%T)"
