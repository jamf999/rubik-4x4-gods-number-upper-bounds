# First programs for the stages 1 and 2 in BTM and SSTM

These programs compute the first version of the Computations 6.1, 6.2 and 8.1 to 8.6 of the paper. The second programs, written to check them, are in
`../../zg8_review/` (BTM) and `../../sstm51_review/` (SSTM).

| Paper | Program | Result | Logs in `logs/` |
|---|---|---|---|
| *BTM* | | | |
| Computation 6.1 | `../../merge12/stage2z.cpp` | the 414,403,404,712 pairs of a wing set and a column within 8 moves | `s2z_btm_all8.log` |
| | `coverz_desc.cpp` | 6,125 of the 30,472 classes of columns are good for 8 moves | `coverz_desc_btm_8.log` |
| | `colgood.cpp` | these classes contain 315,612 of the 1,801,800 columns | `colgood_btm_8.log` |
| Computation 6.2 | `s1p_metric.cpp` | every state is within 7 moves of a good column | `unittest_BTM_zg8.log`, `rawcheck_BTM_zg8_1.log`, `build_BTM_zg8.log`, `verify_BTM_zg8.log` |
| *SSTM* | | | |
| Computation 8.1 | `famtable.cpp` | all 24 columns of the targets with wing sign 1 are good for 7 moves; those with sign −1 are not | `famtable_SSTM_7.log` |
| Computation 8.2 | `../../merge12/stage2z.cpp` | the 530,722,092,104 pairs within 9 moves | `s2z_sstm_all9.log` |
| | `coverz_desc.cpp`, `colgood.cpp` | 7,686 classes with 417,528 columns are good for 9 moves | `coverz_desc_sstm_9.log`, `colgood_sstm_9.log` |
| Computation 8.4 | `s1p_metric.cpp` | the distance of every state from the targets (`p12`) and from the good columns (`zg9`) | `build_SSTM_p12.log`, `build_SSTM_p12_le9.log`, `verify_SSTM_p12_le9.log`, `unittest_SSTM_zg9.log`, `rawcheck_SSTM_zg9_1.log`, `build_SSTM_zg9.log`, `verify_SSTM_zg9.log` |
| Computation 8.5 | `scan2.cpp` | 16,021 of the 6,902,491,710 classes of states are left | `sstm51_extra56.log`; earlier version: `scan2_SSTM16.log`, `scan2check_SSTM16.log` |
| Computation 8.6 | `rowcert_t.cpp` | certificates for all of them | `rowcert_t_SSTM_16_chunk_a?.log`, `rowcert_t_SSTM_16_extra56.log`; `rowcert_t_SSTM_16_counts.log` has the numbers of classes and words |
| | `cert_t.cpp` | the same certificates, confirmed with the code of an older recheck | `r52_geocheck.log`, `cert_t_T16_chunk_a?.log`, `sstm51_extra56.log` |

`decode_list.cpp` writes the classes of a list as masks of centre places, for programs without this numbering of the states. `canon_list.cpp` brings a list
of classes to its canonical form; it was used to compare the 56 classes of Remark 8.8 with those that the second program found. The logs `rowcert_obtm_all`
and `obtm_rv_*` belong to OBTM, see `../README.md`.

`CUBE_DATA=FOLDER ./run_btm49.sh` repeats the part for BTM in about 45 minutes, and `CUBE_DATA=FOLDER ./run_sstm51.sh` the part for SSTM in about 2 hours.

## The good columns

`stage2z` finds all pairs of a wing set and a column within a given distance. `coverz_desc` then decides for one class of columns after the other whether
every pairing of the wings has a legal set within this distance. It starts with the classes that have the largest share of such wing sets, and it stops
after 2,400 seconds. A class that was not decided by then, or that needed too many steps, counts as not good. This is safe, because the proof only uses
that the columns in the list are good:

| | covered (good) | bad | undecided | not started |
|---|---:|---:|---:|---:|
| BTM, 8 moves | 6,125 | 65 | 6 | 24,276 |
| SSTM, 9 moves | 7,686 | 220 | 6 | 22,560 |

A new run decides slightly different classes, depending on the speed of the computer. The lists of the paper are in `programs/data/`, and the second
programs prove every class in them again.

## Two versions of the proof in SSTM

The paper uses two routes: at most 9 moves to a target and then 7, or at most 7 moves to a good column and then 9. The first version of the proof used
three more routes, called `ours`, `zeta` and `zg10` in the logs. Its scan left 15,965 classes (`scan2_SSTM16.log`), and `rowcert_t` made certificates for
them in the four parts `chunk_aa` to `chunk_ad`. The recheck then showed that the three additional routes are not necessary: without them 16,021 classes
are left, the 15,965 and 56 more. `sstm51_extra56.log` contains the scan with only two routes, the comparison of the 56 classes with those of the second
program, and the certificates for them. All certificates hold for either version, because a certificate concerns only its own class.

`checks/two_routes.py` in the main folder repeats the scan with the two routes.

## Notes on the logs

- `zg8`, `zg9`, `zg10`: the special pair is on two opposite faces and its column is good for 8, 9 or 10 moves. `le9` is a table of all classes within
  distance 9.
- `stage2z` does not stop by itself after the distance that is saved. It was ended by hand (`exit 143`).
- The first line of the logs of `cert_t` says `DIFFERENT`, because this program can also compare the list with a list of its own, and none was given.
- `build_SSTM_p12.log` and `build_SSTM_p12_le9.log` are two complete runs with the same counts. The first one saved the classes within distance 10, the
  second one those within distance 9, which the proof uses.
- The numbers with 32 digits in `sstm51_extra56.log` are MD5 sums of the program `scan2` and of its list of classes.
