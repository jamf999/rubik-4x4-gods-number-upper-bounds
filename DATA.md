# Repeating the computations, and the large data files

The programs write tables and lists that are too large for this repository, about 18 GB in all. This file says how to make them again, how long that takes,
and which size and checksum each file has. **No statement of the paper rests on one of these files alone**: the numbers and verdicts are in the log files in
`programs/`. The files are needed only to repeat a single step without the steps before it.

`programs/README.md` says which program belongs to which statement and axiom.

## Before you start

- The programs need macOS on Apple Silicon with `clang++`. Some scripts use `zsh`, and the tests need Python 3 with NumPy.
- All times below were measured on an Apple M4 with 10 cores and 16 GB of memory, often next to other jobs. Run only one program with more than 2 GB at a time.
- All commands start in the main folder of this repository. The programs read and write large files only in the folder `$CUBE_DATA` and in `$TMPDIR`.
  Free disk space of 25 GB is enough for every single step.
- Three small tables (`T1`, `TW` and `PM`, 0.5 GB for each metric) are made in `$TMPDIR/m12data` when a program needs them for the first time, which takes up
  to 5 minutes. Set `M12_DATA` to use another folder.

First set the data folder, and make the tables of good columns from the lists in `programs/data/` (3 seconds):

```sh
export CUBE_DATA=/path/to/cube-data
B="$TMPDIR/cube_bin"; mkdir -p "$B" "$CUBE_DATA"; cp -R programs/data/pilot_* programs/data/stage1p_obtm "$CUBE_DATA/"
clang++ -O3 -std=c++17 -mcpu=native -w -o "$B/colgood" programs/upper/paper_combo/pilot/colgood.cpp
good() { S2_ALLFB=1 "$B/colgood" $1 $2 "$CUBE_DATA/$3" "$CUBE_DATA/$4" 0; }
good 2 ext47 pilot_s2z_btm8/classes_BTM_ext47_all_8.txt  pilot_s2z_btm8/good_BTM_ext47_8.bits
good 0 ext   pilot_s2z_sstm9/classes_SSTM_ext_all_9.txt  pilot_s2z_sstm9/good_SSTM_ext_9.bits
good 0 ext   pilot_s2z_sstm/classes_SSTM_ext_all_10.txt  pilot_s2z_sstm/good_SSTM_ext_10.bits    # only for comparisons in the recheck
```

Do not copy the other folders of `programs/data/` into the data folder before a rerun. They are results of the second programs, and
`zg8_review/rerun.sh` would skip all classes that its file `prove_covered.txt` lists.

## The second programs

These are enough to establish all axioms except the cited one, `cube3_diameter`. They take about seven hours in all. Paths are relative to `programs/upper/`.

| Axioms | Commands | Time, memory, disk |
|---|---|---|
| `sstm_stage3` | `search_sstm_run 0 10 14`, see below | 1.5 h, 4.7 GB, 2 GB |
| `obtm_stage3` | `search_obtm_run 1 11 15 reserve=4` | 1.5 h, 6.8 GB, 3 GB |
| `btm_stage3` | `search 2 10 13 mode=axes reserve=3`, then `btm49_review/rerun.sh WORKDIR build balls old15` | 58 min, 6.6 GB, 8 GB; then 70 s, 6.5 GB, 6 GB |
| `btm_stage1` | `zg8_review/rerun.sh` | 22 min for the columns, 1 min for stage 1, some minutes for tests; 1.9 GB, 0.5 GB |
| `obtm_columns`, `obtm_stage1` | `obtm54_review/run_all.sh`. It compares its results with lists of the first programs, so run `paper_combo/run_obtm54.sh` before it | 20 min, 1.8 GB, 2 GB |
| `sstm_columns7`, `sstm_stage1` | `sstm51_review/run_all.sh`. It checks the certificates of the first program, so run `paper_combo/pilot/run_sstm51.sh` before it | 1.5 h, 3.9 GB, 0.5 GB. Of this 28 min are for the columns, 2 min for stage 1 and 20 min for the certificates |
| `btm2_stage1`, `btm2_stage2` | `merge12_review/rerun.sh WORKDIR` | 15 min, 2 GB, 12 GB |
| `btm2_last_move` | `btm49_review/rerun.sh WORKDIR`. It needs `bad_all.txt.gz` and `cert_all.txt.gz` of the first programs (No. 7 below) | 35 min, 6.5 GB, 10 GB |

`WORKDIR` is any folder for temporary files; delete it afterwards. The three searches for stage 3 are built and started like this:

```sh
cd programs/upper/ms3_review
for p in search search_sstm_run search_obtm_run; do clang++ -O3 -std=c++17 -mcpu=native -w -o "$B/$p" $p.cpp; done
nice "$B/search_sstm_run" 0 10 14 | tee "$CUBE_DATA/sstm.log"; python3 claims.py "$CUBE_DATA/sstm.log" sstm     # compares every layer with the first program
```

They write to `$CUBE_DATA/ms3_review/`, and the same command goes on after an interruption. The long steps of some scripts wait until enough memory is free.
The scripts in `zg8_review/`, `obtm54_review/`, `sstm51_review/` and `merge12_review/` write their logs over those in the repository, so `git diff` shows afterwards
what is different (times, at least). All other scripts leave the logs of the repository alone.

**Without any large search** three commands play saved solutions on a cube of 96 stickers, in a few seconds each: `zg8_review/finish.sh check` (200 positions in
BTM), `python3 replay.py solutions.txt` in `sstm51_review/` (516 positions in SSTM) and `btm49_review/rerun.sh WORKDIR quick` (the second proof in BTM).

## The first programs

They take about ten hours in all. In most of them the metric is 0 for SSTM, 1 for OBTM and 2 for BTM.

| No. | What | Command | Time, memory, disk |
|---|---|---|---|
| 1 | stage 3 in OBTM, SSTM and BTM (Computation 5.1) | `MS3_DIR="$CUBE_DATA/ms3" merged_stage3 1`; the same with 0 and with 2 | OBTM 162 min, 4.3 GB, 2 GB; SSTM 94 min, 2.4 GB, 5 GB; BTM 29 min, 5.7 GB, 10 GB |
| 2 | the 224 states with compound moves (5.2) | `dist33` | 30 s, 1.8 GB |
| 3 | stage 3 in BTM with all 33 turns (Remark 5.3) | `MS3_KEEP=1 merged_stage3_btmc` | 29 min, 5.8 GB, 5 GB |
| 4 | stages 1 and 2 in BTM (6.1 and 6.2) | `paper_combo/pilot/run_btm49.sh` | 45 min, 5.7 GB, 10 GB |
| 5 | stages 1 and 2 in OBTM (7.1 to 7.3) | `paper_combo/run_obtm54.sh` | 20 min, 2.3 GB, 4.5 GB |
| 6 | stages 1 and 2 in SSTM (8.1 to 8.6) | `paper_combo/pilot/run_sstm51.sh` | 2 h, 5.7 GB, 13 GB |
| 7 | the second proof in BTM (6.4 to 6.6) | see below | 1.5 h, 5.8 GB, 7 GB |

No. 1 to 3 are single files in `programs/upper/` (`merged_stage3.cpp`, `btm_compound/dist33.cpp`, `merged_stage3_btmc.cpp`). They are built with
`clang++ -O3 -std=c++17 -mcpu=native -w -o NAME NAME.cpp`.

No. 4 and 6 begin with a test of all columns, which takes 40 minutes. The scripts skip it when they find a list of classes in the data folder, as after the
preparation above. The test stops after a fixed time, so a new run decides slightly different classes; the paper uses the lists in `programs/data/`.

No. 7 consists of these commands, followed by the table of commands in `programs/upper/btm_compound/README.md`, section 5 (80 minutes):

```sh
cd programs/upper; export S2_DIR="$CUBE_DATA/pilot_s2z_btm"; mkdir -p "$S2_DIR"
for p in stages merge12/stage2z merge12/coverz; do clang++ -O3 -std=c++17 -mcpu=native -w -o "$B/$(basename $p)" $p.cpp; done
"$B/stages" 2 1                                     # Computation 6.4: 7 s, 0.2 GB
S2_SAVE="8 9" "$B/stage2z" 2 ext47                  # all distances of stage 2: 137 s, 5.7 GB
"$B/coverz" 2 ext47 prove 9                         # Computation 6.5: 100 s, 0.9 GB
```

The recheck of Computation 6.6 reads the results of these commands from `$CUBE_DATA/btmc_depth14/`. `T` is the scratch folder of the table in
`btm_compound/README.md`:

```sh
mkdir -p "$CUBE_DATA/btmc_depth14"; cp "$T"/work/res13.* "$CUBE_DATA/btmc_depth14/"
gzip -c "$T/bad/bad_all.txt" > "$CUBE_DATA/btmc_depth14/bad_all.txt.gz"; gzip -c "$T/cert.txt" > "$CUBE_DATA/btmc_depth14/cert_all.txt.gz"
```

## The files

The files marked with (c) are in `programs/data/`. The others are not published; they are on the computer where the programs ran, and all of them can be made
again. "Made by" gives the number in the table of the first programs, or the script of the second programs. For `NAME.*` the SHA-256 is that of `cat NAME.*`.

| File | Bytes | SHA-256 | Made by |
|---|---:|---|---|
| *stage 3* | | | |
| `obtm_depth16/res15.*` | 286,815,069 | `8e9be42dd4e05569374945a717c47af2e24a3d511eb758243ff90f7c7d4d8977` | 1, OBTM, with `MS3_KEEP=1` |
| `sstm_deepest/res14.*` | 779,742,748 | `49cdd00608a473f2d633e45dc9b40149b3db5282013fd624f7092913244698a2` | 1, SSTM, with `MS3_KEEP=1` |
| `btmc_depth14/res13.*` | 686,745,938 | `3232590bdad524b15da7760c2f21afcbfbbb9a228e51c37cbbea38de248229c6` | 3 |
| *BTM* | | | |
| `pilot_s2z_btm8/R_BTM_ext47_all_8.bin` | 4,845,104,736 | `4e7d8798093bcd6ea0125ba13418afa60c10572a5527630ac700414e1eb20351` | 4 |
| `pilot_s2z_btm8/classes_BTM_ext47_all_8.txt` (c) | 333,410 | `6e2414e11c1936745b4429fc3a9f18b0ca55701221f1be908df2ad17aebfdbf6` | 4 |
| `pilot_s2z_btm8/good_BTM_ext47_8.bits` | 4,194,304 | `345c09008e60b562918bcbc7117b8ae9d37d6926bd78c9bf90c96318a86746f3` | 4, or the preparation above |
| `stage1p_btm_zg8/le6.bits` | 877,453,584 | `e40f0da7d5654159fa97276bbd415694feabf60685bed4f2c833a3f9413fe2b9` | 4 |
| `zg8_review/ball5.bin` | 290,089,924 | `a9f224fd75acff9b3257a6242271fd94f89c62176a7991e1c505136189efeee6` | `zg8_review/rerun.sh` |
| `zg8_review/reach8.txt` | 827,875 | `e81af75fcf14e72fcbfea9b4fe83185ca58edb7d9300fb73e5471831dea3cfe3` | the same |
| `zg8_review/prove_covered.txt` (c) | 208,434 | `d7eada6bfb50a1262e1bc18b9b5582fbf292e00b49415760687c202cf87b736e` | the same |
| `zg8_review/prove_bad.txt` | 6,250 | `98595e602165baf34acde9f3f2490971006f0cae5550dd864639a33cfb1db267` | the same |
| `zg8_review/prove_undecided.txt` | 203 | `6be38946d240059a09f87c3f4337c2ccef92a3dc7829ad780275a93b39805dc3` | the same |
| `zg8_review/pairdist.bin` | 119,750,400 | `68f32d4cc14b5cd3c372ce2feeac9b5cbd2b19ece066ee175df5b6b2892f1759` | `zg8_review/finish.sh all`, 2 min |
| `zg8_review/finish_random.txt` | 871,223 | `1a46c038d114a701855cf06bd5cc9f7db3f56dd22f43199780955edc366aad39` | the same |
| `zg8_review/finish_deep.txt` | 507,843 | `22a0150f2ee8409dab4958ab7b3d93a51f07a38e32e68da320ec93ab4397f858` | the same |
| `zg8_review/finish_hard.txt` | 186,860 | `0d541e1573d51a29a0f4814fe737ede9f2e3fda83d8fff1c90d9fb3bbba78371` | the same |
| *BTM, second proof* | | | |
| `btmc_depth14/bad_all.txt.gz` | 6,098,869 | `1e5ab10bffda13c8766340b3d4630e3dd475e45a5c4c637fccddf8b7b7a00518` | 7 |
| `btmc_depth14/cert_all.txt.gz` | 25,406,033 | `726bc1f96e77c90a6879f06a05187152d510bd5e2b2902ec7cc149ac2ac5e7f6` | 7 |
| *OBTM* | | | |
| `stage1p_obtm/stage1p_OBTM.tab` | 1,754,782,512 | `92781cbfdda50ce3f44bc9c214be27ccf7d29157b6513c92c13a80d7fdfcabf8` | 5 |
| `stage1p_obtm/layer_12.bin` | 139,760 | `9681857ff9ed2134e618cf62ae80d312e196f9fc6d07d378ba91bd3b8b1ee0cc` | 5 |
| `stage1p_obtm/uncovered.txt` (c) | 29,030 | `14892c85819b2c3308763b80099b2d32d5fbebf11ba35fb102bdb8f848a232f9` | 5; only for comparisons |
| `stage1p_obtm/certs_uncovered.txt` | 9,213,932 | `4313a35d9c819274f04651125702d8e4b9658b3cc0f53ebf27dddd88f5465070` | 5; only for comparisons |
| `obtm_s1_all/certs_all17470.txt` | 194,644,448 | `fa0a098642494ccf7caeb54c37d035fa4cf504f48f8e9c3762b29e1fb6b45ba0` | 5 |
| *SSTM* | | | |
| `pilot_s2z_sstm9/R_SSTM_ext_all_9.bin` | 4,845,104,736 | `0d3abbe4ecb270d331163a08229153764a5aa266b3206d533c6aa4abc3eb7d60` | 6 |
| `pilot_s2z_sstm9/classes_SSTM_ext_all_9.txt` (c) | 424,499 | `e8cdf722c00b390eb59f35bbeb9b8b8c427dedd09fff958b27f0f04acf15c97e` | 6 |
| `pilot_s2z_sstm9/good_SSTM_ext_9.bits` | 4,194,304 | `7cc34cb07180879bf44f784a32939f59c1c0b3cba1d871240e40353a67ce0749` | 6, or the preparation above |
| `stage1p_sstm/stage1p_SSTM.tab` | 1,754,782,512 | `b6e580a033d713e803f64af26a8cd1c5acf595a83176f15b64e5ef0ebcfbb441` | 6, there in the folder `stage1p_sstm51_p12` |
| `stage1p_sstm51_p12/le9.bits` | 877,453,584 | `d61cc601332a435d00b3417c41762ebbe653bf3f42a6a47bc2a7641ddddf53b0` | 6 |
| `stage1p_sstm_zg9/le7.bits` | 877,453,584 | `1d67d2f21b17a4002c9eb49578a6d3af177e1416919a34b4e001880d2074cedb` | 6 |
| `sstm51_min/uncovered16_two_routes.bin` | 128,168 | `99c31d7dd9eb1503637d8ab79ba2374faff85ead8739b3120a4c150e7c89b767` | 6 |
| `sstm51_scan/rc16/chunk_aa.certs_sample4000_seed2026.txt` | 9,386,182 | `a43681132db6c4792ea139cb4860b93b8404df96dfa27086a6a993e97de1af7c` | see below |
| `sstm51_scan/rc16/chunk_ab.certs_sample4000_seed2026.txt` | 9,313,995 | `140646a2c954822c9bbe9df8696325871c3bc5b092094aab1306756d2148cda5` | see below |
| `sstm51_scan/rc16/chunk_ac.certs_sample4000_seed2026.txt` | 9,476,899 | `3b65952be3ed86d6ae769062dc4d9fbfb21f67731bc4e37f4573ea8614aa76a6` | see below |
| `sstm51_scan/rc16/chunk_ad.certs_sample3965_seed2026.txt` | 9,300,204 | `69739895ba79c0c75598c8552b9c0ae2ce719cf9858213ffd0324e8432e672b6` | see below |
| `sstm51_min/extra56.bin.certs_sample56_seed2026.txt` (c) | 137,638 | `37f620cea2ae81200644f9cd65ea3dfe179e0bf0881f5b8f5348e58ed84f359c` | see below |
| `sstm51_review/z9_claim.txt` (c) | 43,063 | `2410f5ba7ad70a0ca13eef0ec5670eb56c9978327044b346cfaf275e5abd8d84` | `sstm51_review/run_all.sh` |
| `sstm51_review/unc_min.txt` (c) | 380,019 | `a5404764f4c8f8ba1163bf0775168c8fc07b01dc7d351d82db2d4f31ba94e1ce` | the same |
| `sstm51_review/cert_both.txt` | 1,144,779 | `dcf1f8eb2d42c61817e2d5101e0ca0706a80ceccdfea05febc8f03240138573e` | the same |
| `pilot_s2z_sstm/classes_SSTM_ext_all_10.txt` (c) | 1,146,669 | `daa860ba0face63160d9f615f9e48743b66451f33976388736a6d801fae1c449` | the first steps of 6 with 10 moves in place of 9, 15 min; only for comparisons |
| `pilot_s2z_sstm/good_SSTM_ext_10.bits` | 4,194,304 | `bc47b651e4a3cae6bb6d8d49945ff8b1545c4a8932c87ca4758538e2aa6f6fbc` | the preparation above; only for comparisons |

The certificates for SSTM were made in five parts: `chunk_aa` to `chunk_ad` for the 15,965 classes of an earlier version of the proof, and `extra56` for the
56 classes that were added later (Remark 8.8 of the paper). `run_sstm51.sh` makes them for all 16,021 classes in one run and one file, `chunk_aa`. The recheck
reads either form.

## What is in `programs/data/`

| File | Contents |
|---|---|
| `pilot_s2z_btm8/classes_BTM_ext47_all_8.txt` | the verdict of the first program for 6,196 classes of columns in BTM with 8 moves; 6,125 of them are good |
| `pilot_s2z_sstm9/classes_SSTM_ext_all_9.txt` | the same for 7,912 classes in SSTM with 9 moves; 7,686 are good |
| `pilot_s2z_sstm/classes_SSTM_ext_all_10.txt` | the same with 10 moves; only for comparisons |
| `stage1p_obtm/uncovered.txt` | the 764 classes in OBTM that an earlier and shorter argument left; only for comparisons |
| `zg8_review/prove_covered.txt` | the 6,125 good classes in BTM, proved by the second program |
| `sstm51_review/z9_claim.txt` | the 7,686 good classes in SSTM in the numbering of the second program |
| `sstm51_review/unc_min.txt` | the 16,021 classes of Computation 8.5, found by the second program |
| `sstm51_min/extra56.bin.certs_sample56_seed2026.txt` | the certificates of the first program for the 56 classes of Remark 8.8 |
