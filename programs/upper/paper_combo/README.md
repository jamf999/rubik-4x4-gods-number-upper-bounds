# First programs for the stages 1 and 2 in OBTM

These programs compute the first version of the Computations 7.1 to 7.3 of the paper. The second programs, written to check them, are in
`../obtm54_review/`. The plan (at most 11 moves to a target, then 7; certificates for the states at distance 12) was learned from J. Byun's
preprint, and certificates of this kind were first used by V. Kuznetsov; see Section 1.3 of the paper. The programs here are our own.

| Paper | Program | Result | Logs |
|---|---|---|---|
| Computation 7.1 | `families.cpp` | From all 24 columns of the targets with wing sign 1 stage 2 needs at most 7 moves. Only 6 of them are different, and these were searched completely. With wing sign −1 this is false | `logs/families_obtm7_long.log`, `logs/families_obtm7_common.log` |
| Computation 7.2 | `stage1p_table.cpp` | the distance of every state from the targets; it is at most 12 | `logs/s1pt_unittest.log`, `logs/s1pt_rawcheck5.log`, `logs/s1pt_build.log`, `logs/s1pt_verify_big.log` |
| Computation 7.3 | `rowcert.cpp` | certificates for all 17,470 classes at distance 12 | `pilot/logs/rowcert_obtm_all.log`, `pilot/logs/rowcert_obtm_all.time` |
| Computation 7.3 | `../obtm54_review/cert.cpp` | the second program confirms all these certificates | `pilot/logs/obtm_rv_*` |

`CUBE_DATA=FOLDER ./run_obtm54.sh` repeats everything in about 20 minutes. The folder `pilot/` contains the first programs for BTM and SSTM.

The headers `m12_common.h`, `m12_canon.h` and `m12_tables.h` hold the numbering of the states. The programs also use three small tables of exact
distances (`T1`, `TW` and `PM`, 0.5 GB for each metric). They make them when they are missing, in the folder `$M12_DATA` or else in `$TMPDIR/m12data`.

## Results

Distances from the targets (`logs/s1pt_build.log`):

| Distance | Classes | States |
|---|---:|---:|
| at most 8 | 128,695,156 | 24,688,314,456 |
| 9 | 1,242,871,835 | 238,595,221,344 |
| 10 | 4,670,577,531 | 896,710,199,856 |
| 11 | 860,329,718 | 165,174,571,728 |
| 12 | 17,470 | 3,340,416 |
| all | 6,902,491,710 | 1,325,171,647,800 |

A class consists of the states that arise from one state by the 48 symmetries of the cube, by exchanging the two colours of the special pair, and by
exchanging the other two pairs. Both totals agree with Burnside's lemma.

Certificates: 4,714,093 words of 12 moves for the 17,470 classes, at most 462 for one class. For every class the wing sets that are not reached are
fewer than 2,048 (at most 2,046), so each pairing of the wings has a legal set that is reached within 6 more moves. No search was necessary.

## Checks

| Check | Result |
|---|---|
| All 27 moves of cost 2 are products of two moves of cost 1 and a rotation of the whole cube; targets and moves are closed under the symmetries | holds |
| Search with all 63 moves and without symmetry against the search by classes, distances 0 to 5 | equal |
| Search for shortest solutions without the table, for 100,000 random states and all 17,470 classes at distance 12 | no difference |
| All words of the certificates, played by the second program with its own model of the cube | all end at a target, and all 17,470 counts agree |

## Notes on the logs

- `G'` is the set of the starts of stage 3 together with their complements, 144 states in all. A "cut" is a wing set up to complement. The log counts
  156,350 cuts that all 24 columns have in common; Section 10.4 of the paper compares this number with Kuznetsov's.
- The two logs of `families.cpp` come from earlier versions of the program, which made the same searches but printed less or in another form. The
  command is `families METRIC K HASHBITS SECONDS`: `families 1 7 24 400` for `families_obtm7_long.log` and `families 1 7 22 400` for
  `families_obtm7_common.log`. The number of hash bits changes only the use of memory.
- `rowcert sample 17470` takes every class at distance 12 exactly once.
- `logs/s1pt_scan.log` and `logs/rowcert_uncovered.log` belong to an earlier and shorter argument. There 9,576 of the 17,470 classes are covered by
  another stage 1 for the same pair of colours, 6,393 and 737 by one of the other two pairs, and only the remaining 764 classes need certificates.
  The proof in the paper does not use this. The recheck still compares its own numbers with these logs and with the list of the 764 classes
  (`uncovered.txt` in `programs/data/stage1p_obtm/`).
