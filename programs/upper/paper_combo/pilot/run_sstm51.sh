#!/bin/bash
# run_sstm51.sh -- the first programs for the stages 1 and 2 in SSTM (Computations 8.1 to 8.6 of the paper): about 2 hours, at most 5.7 GB of
# memory, 13 GB of disk.
#   CUBE_DATA=FOLDER ./run_sstm51.sh
# The commands and settings are those of the runs in logs/, with two differences.  An earlier version of the proof used three more routes, and its
# scan left 15,965 classes; so the certificates in logs/ were made for these classes in four parts and for the other 56 classes of the paper in a
# fifth run.  Here one run makes them for all 16,021 classes.  And the commands were run one by one; the script as a whole was not run.  New logs
# go to $OUT (default $CUBE_DATA/logs), never over the logs of the repository.
# Steps 2 and 3 are skipped if the list of classes exists.  The column test stops after a fixed time, so a new run decides slightly different
# classes; to continue with the list that the paper uses, copy it first:   cp -R ../../../data/pilot_s2z_sstm9 "$CUBE_DATA/"
set -e -o pipefail
cd "$(dirname "$0")"
D="${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}"; L="${OUT:-$D/logs}"; B="${TMPDIR:-/tmp}/cube_bin"
S="$D/pilot_s2z_sstm9"; R="$S/R_SSTM_ext_all_9.bin"; C="$S/classes_SSTM_ext_all_9.txt"; G="$S/good_SSTM_ext_9.bits"
RC="$D/sstm51_scan/rc16"      # the recheck ../../sstm51_review/run_certs.sh reads the certificates from this folder
mkdir -p "$B" "$L" "$S" "$RC" "$D/sstm51_min"
export S2_ALLFB=1 S2_DIR="$S" S2_THREADS=6 S2_CAP_GB=6.5 M12_THREADS=6
run() { local n=$1; shift; echo "== $(date +%T) $n"; nice -n 10 "$@" > "$L/$n.log" 2>&1 || { tail -3 "$L/$n.log"; echo "FAILED: see $L/$n.log"; exit 1; }; tail -1 "$L/$n.log" | cut -c1-200; }
for p in ../../merge12/stage2z coverz_desc colgood famtable s1p_metric scan2 rowcert_t cert_t ../../sstm52_review/geocheck; do clang++ -O3 -std=c++17 -mcpu=native -w -o "$B/$(basename $p)" $p.cpp; done

run famtable_SSTM_7 env M12_MEMCAP=1500000000 M12_THREADS=3 "$B/famtable" 0 7 24 1800                # 1. Computation 8.1: 48 s, 0.3 GB
if [ ! -s "$C" ]; then
  if [ ! -s "$R" ]; then      # 2. all pairs (wing set, column) within 9 moves: 43 s, 5.7 GB.  stage2z goes on after distance 9, so it is stopped when the table is saved
    echo "== $(date +%T) s2z_sstm_all9"
    S2_SAVE="9 9" nice -n 10 "$B/stage2z" 0 ext > "$L/s2z_sstm_all9.log" 2>&1 & p=$!
    until [ -s "$R" ] || ! kill -0 $p 2>/dev/null; do sleep 2; done
    kill $p 2>/dev/null || true; wait $p 2>/dev/null || true
    [ -s "$R" ] || { tail -3 "$L/s2z_sstm_all9.log"; echo "FAILED: no table"; exit 1; }
  fi
  run coverz_desc_sstm_9 env S2_NODES=2e7 S2_SECONDS=2400 "$B/coverz_desc" 0 ext 9 "$C.part"      # 3. Computation 8.2, which columns are good: 40 min, 4.9 GB
  mv "$C.part" "$C"
fi
run colgood_sstm_9 "$B/colgood" 0 ext "$C" "$G" 0                                                   # the good columns as a bit table: 1 s
P12=stage1p_sstm51_p12; ZG9=stage1p_sstm_zg9                                                        # 4. Computation 8.4: distances to the targets and to the good columns
run unittest_SSTM_p12 env S1P_DIR="$D/$P12" "$B/s1p_metric" SSTM p12 unittest
run build_SSTM_p12_le9 env S1P_DIR="$D/$P12" S1P_SNAP=9 M12_MEMCAP=6500000000 "$B/s1p_metric" SSTM p12 build      # 93 s, 2.5 GB
run verify_SSTM_p12_le9 env S1P_DIR="$D/$P12" M12_MEMCAP=4000000000 "$B/s1p_metric" SSTM p12 verify 2000 50 9
run unittest_SSTM_zg9 env S1P_DIR="$D/$ZG9" S1P_GOOD="$G" "$B/s1p_metric" SSTM zg unittest
run rawcheck_SSTM_zg9_1 env S1P_DIR="$D/$ZG9" S1P_GOOD="$G" M12_MEMCAP=4000000000 "$B/s1p_metric" SSTM zg rawcheck 1
run build_SSTM_zg9 env S1P_DIR="$D/$ZG9" S1P_GOOD="$G" S1P_SNAP=7 M12_MEMCAP=6500000000 "$B/s1p_metric" SSTM zg build      # 41 s, 2.5 GB
run verify_SSTM_zg9 env S1P_DIR="$D/$ZG9" S1P_GOOD="$G" M12_MEMCAP=4000000000 "$B/s1p_metric" SSTM zg verify 2000 100 7
export SC_ROUTES="p12:$P12:9,zg:$ZG9:7:$G"                                                          # 5. Computation 8.5: the classes that no route covers
run scan2_SSTM16 env M12_MEMCAP=6500000000 "$B/scan2" SSTM 16 scan sstm51_min uncovered16_two_routes.bin      # 280 s, 1.9 GB
run scan2check_SSTM16 env M12_MEMCAP=3000000000 "$B/scan2" SSTM 16 check sstm51_min uncovered16_two_routes.bin 2000 7      # 2,000 classes again without the tables
cp "$D/sstm51_min/uncovered16_two_routes.bin" "$RC/chunk_aa"; n=$(($(wc -c < "$RC/chunk_aa") / 8))   # 8 bytes per class
run rowcert_t_SSTM_16 env S1P_DIR="$D/$P12" M12_MEMCAP=5000000000 "$B/rowcert_t" SSTM 16 "$RC/chunk_aa" sample $n     # 6. Computation 8.6: certificates for all classes: 33 min, 2.0 GB
run geocheck "$B/geocheck" "$D/sstm51_min/up4map.txt"                                               # 7. the same certificates, decided by an older checker: 31 min, 0.5 GB
run cert_t_T16 env R52_T=16 R52_THREADS=6 "$B/cert_t" "$D/sstm51_min/up4map.txt" "$RC/chunk_aa" "$RC/chunk_aa.certs_sample${n}_seed2026.txt" /dev/null
echo "== $(date +%T) done; $n classes had to be certified"
