#!/bin/bash
# run_obtm54.sh -- the first programs for the stages 1 and 2 in OBTM (Computations 7.1 to 7.3 of the paper): about 20 minutes, at most 2.3 GB of
# memory, 4.5 GB of disk.
#   CUBE_DATA=FOLDER ./run_obtm54.sh
# The commands and settings are those of the runs in logs/ and pilot/logs/.  They were run one by one, step 3 on a copy of the folder stage1p_obtm;
# the script as a whole was not run.  New logs go to $OUT (default $CUBE_DATA/logs), never over the logs of the repository.
set -e -o pipefail
cd "$(dirname "$0")"
D="${CUBE_DATA:?set CUBE_DATA to a folder for the data files, see DATA.md}"; L="${OUT:-$D/logs}"; B="${TMPDIR:-/tmp}/cube_bin"
S="$D/stage1p_obtm"; M="$D/obtm_s1_all"; V=../obtm54_review
mkdir -p "$B" "$L" "$S" "$M/rv"
export M12_THREADS=6 S1P_DIR="$S"
run() { local n=$1; shift; echo "== $(date +%T) $n"; nice -n 10 "$@" > "$L/$n.log" 2>&1 || { tail -3 "$L/$n.log"; echo "FAILED: see $L/$n.log"; exit 1; }; tail -1 "$L/$n.log" | cut -c1-200; }
for p in families stage1p_table rowcert pilot/decode_list; do clang++ -O3 -std=c++17 -mcpu=native -w -o "$B/$(basename $p)" $p.cpp; done
for p in geomcheck b7 cert; do clang++ -O3 -std=c++17 -mcpu=native -w -o "$B/rv_$p" $V/$p.cpp; done

run families_obtm7 env M12_MEMCAP=1500000000 "$B/families" 1 7 24 400                               # 1. Computation 7.1: 100 s to 5 min, 0.5 GB
run s1pt_unittest "$B/stage1p_table" unittest                                                       # 2. Computation 7.2
run s1pt_rawcheck5 env M12_MEMCAP=1500000000 "$B/stage1p_table" rawcheck 5
run s1pt_build env M12_MEMCAP=4000000000 "$B/stage1p_table" build                                   #    158 s, 1.8 GB
run s1pt_verify_big env M12_MEMCAP=4000000000 "$B/stage1p_table" verify 100000 17470                #    191 s, 2.2 GB: 100,000 random states and all classes at distance 12 without the table
run rowcert_obtm_all env M12_MEMCAP=4000000000 "$B/rowcert" sample 17470 4000 600                   # 3. Computation 7.3: certificates for all 17,470 classes at distance 12: 370 s, 2.1 GB
mv "$S/certs_sample.txt" "$M/certs_all17470.txt"
run decode_list "$B/decode_list" SSTM "$S/layer_12.bin" "$M/layer12_decoded.txt"                    # 4. the same certificates, checked by the second program: 142 s, 0.4 GB
sed 's/^CLS //' "$M/layer12_decoded.txt" > "$M/layer12_all.txt"                                     #    (the numbers of the classes are the same for all metrics)
export RV_DATA="$M/rv" RV_DCACHE="$M/rv/famD.bin" RV_THREADS=6
run obtm_rv_geomcheck "$B/rv_geomcheck" "$M/rv/up4map.txt"
run obtm_rv_b7_sizes "$B/rv_b7" sizes
run obtm_rv_cert_author_all "$B/rv_cert" author "$M/certs_all17470.txt" "$M/layer12_all.txt" "$M/rv/up4map.txt"
run s1pt_scan "$B/stage1p_table" scan                                                               # 5. only for the comparisons in obtm54_review/: the classes that two other
run rowcert_uncovered env M12_MEMCAP=4000000000 "$B/rowcert" uncovered 4000 600                     #    routes do not cover, and certificates for these 764 classes: 81 s, 2.0 GB
echo "== $(date +%T) done"
