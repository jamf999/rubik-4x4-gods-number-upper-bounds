#!/bin/bash
# run_certs.sh -- all certificates.  1. every certificate of the authors is decided by my checker; 2. they are matched with my own list of uncovered classes
#    (in the run of the logs these were the authors' certificates for 15,965 classes, in four files chunk_aa to chunk_ad);
# 3. own certificates for the classes that are left when only the routes p12 and zg9 are used; 4. the match for that shorter list of routes.
cd "$(dirname "$0")"
O="${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}/sstm51_review"; B="$O/bin"; RC="$CUBE_DATA/sstm51_scan/rc16"; export T51_THREADS=${T51_THREADS:-8}
echo "== $(date +%T) own certificates for the 56 classes"
./slot.sh
sort "$O/unc_min.txt" > "$O/t1"; sort "$O/unc_full.txt" > "$O/t2"; comm -23 "$O/t1" "$O/t2" > "$O/extra56.txt"; rm "$O/t1" "$O/t2"
nice "$B/cert" make "$O/extra56.txt" "$O/cert_made.txt" extra56_words.txt 200 > logs/cert_make.log 2>&1; echo "exit $?"; tail -3 logs/cert_make.log
nice "$B/cert" own "$O/cert_extra.txt" extra56_words.txt > logs/cert_own.log 2>&1; echo "exit $?"; tail -3 logs/cert_own.log
echo "== $(date +%T) all certificates of the authors"
./slot.sh
nice "$B/cert" check "$O/up4map.txt" "$O/cert_all.txt" "$RC"/chunk_a?.certs_sample*_seed2026.txt > logs/cert_check.log 2>&1; echo "exit $?"; tail -3 logs/cert_check.log
"$B/cert" match "$O/cert_all.txt" "$O/unc_full.txt" > logs/cert_match_full.log 2>&1; echo "exit $?"; tail -2 logs/cert_match_full.log
cat "$O/cert_all.txt" "$O/cert_extra.txt" > "$O/cert_both.txt"
"$B/cert" match "$O/cert_both.txt" "$O/unc_min.txt" > logs/cert_match_min.log 2>&1; echo "exit $?"; tail -2 logs/cert_match_min.log
echo "CERTS DONE $(date +%T)"
