# The programs

Eleven of the twelve axioms of the Lean proof are results of computer searches. This folder contains the programs that made these searches, their log
files, and small lists of results. Almost every computation was made twice: by a *first program*, and by a *second program* that was written later to check
it and shares no code with it. `../DATA.md` has the commands, the running times and the large data files, which are not in this repository.

## Which program belongs to which statement

Paths are relative to `upper/`; `pilot/` stands for `paper_combo/pilot/`.

| Paper | Axiom, or part of it | First program | Second program |
|---|---|---|---|
| Computation 5.1, stage 3 | `obtm_stage3`, `sstm_stage3` | `merged_stage3.cpp` | `ms3_review/search_obtm_run.cpp`, `ms3_review/search_sstm_run.cpp` |
| Computation 5.2, stage 3 with compound moves | `btm_stage3` | `merged_stage3.cpp`, then `btm_compound/dist33.cpp` | `ms3_review/search.cpp`, then `btm49_review/s3.cpp` |
| Remark 5.3 (not needed for a bound) | | `merged_stage3_btmc.cpp` | none |
| *BTM* | | | |
| Computation 6.1, good columns | `btm_stage1` | `merge12/stage2z.cpp`, `pilot/coverz_desc.cpp`, `pilot/colgood.cpp` | `zg8_review/reach.cpp`, `zg8_review/prove.cpp` |
| Computation 6.2, stage 1 | `btm_stage1` | `pilot/s1p_metric.cpp` | `zg8_review/table.cpp` |
| *BTM, second proof* | | | |
| Computation 6.4 | `btm2_stage1` | `stages.cpp` | `merge12_review/s1rule.cpp`, `btm49_review/stage1.h` |
| Computation 6.5 | `btm2_stage2` | `merge12/stage2z.cpp`, `merge12/coverz.cpp` | `merge12_review/labels.cpp`, `btm49_review/s2.cpp`, `btm49_review/bad.cpp` |
| Computation 6.6 | `btm2_last_move` | `btm_compound/bad12.cpp`, `btm_compound/rescue.cpp`, `btm_compound/verify33.cpp` | `btm49_review/bad.cpp`, `btm49_review/cert.cpp`, `btm49_review/s3.cpp` |
| *OBTM* | | | |
| Computation 7.1, columns | `obtm_columns` | `paper_combo/families.cpp` | `obtm54_review/b7.cpp` |
| Computation 7.2, stage 1 | `obtm_stage1` | `paper_combo/stage1p_table.cpp` | `obtm54_review/s1p.cpp` |
| Computation 7.3, certificates | `obtm_stage1` | `paper_combo/rowcert.cpp` | `obtm54_review/cert.cpp` |
| *SSTM* | | | |
| Computation 8.1, columns | `sstm_columns7` | `pilot/famtable.cpp` | `sstm51_review/cert.cpp`, called with `lemma` |
| Computation 8.2, good columns | `sstm_stage1` (`Columns9`) | `merge12/stage2z.cpp`, `pilot/coverz_desc.cpp`, `pilot/colgood.cpp` | `sstm51_review/zcol.cpp` |
| Computations 8.4 and 8.5, stage 1 and the scan | `sstm_stage1` (`Routes16`) | `pilot/s1p_metric.cpp`, `pilot/scan2.cpp` | `sstm51_review/scan.cpp` |
| Computation 8.6, certificates | `sstm_stage1` (`Certificates16`) | `pilot/rowcert_t.cpp` | `sstm51_review/cert.cpp` |
| Table 12 in Appendix A (not needed for a bound) | | `merge12/stage2z.cpp` | `merge12_review/layers.cpp` |

The twelfth axiom, `cube3_diameter`, is the theorem that every position of the 3×3×3 cube is solved by at most 20 face turns. It is cited, and no program here
repeats it. The comment at each axiom in `../lean/UpperBounds/Axioms.lean` and `../lean/UpperBounds/Second.lean` names the log files, too.

## The folders in `upper/`

| Folder or file | Contents |
|---|---|
| `up4.h` | the cube as tables: 63 block turns, 48 symmetries. The first programs include it, and Lean proves that it describes the same cube as the formal proof (`../lean/UpperBounds/Tables.lean`). It was written by `gen_up.py`, which uses `gen4.py` and `explore.py` |
| `merged_stage3.cpp`, `merged_stage3_btmc.cpp` | stage 3; logs `full_run_sstm.log`, `full_run_obtm_D16.log`, `full_run_D15.log` (BTM) and `btm_compound/logs/full_run_btmc_D14.log` |
| `stages.cpp`, `upper_stages.log` | all stages of an older and simpler proof. The paper uses only stage 1 in BTM from it |
| `merge12/` | first programs for stage 2 as a whole |
| `paper_combo/` | first programs for the stages 1 and 2 in OBTM |
| `paper_combo/pilot/` | first programs for the stages 1 and 2 in BTM and SSTM |
| `btm_compound/` | first programs for the compound moves in stage 3 and for the second proof in BTM |
| `ms3_review/` | second programs for stage 3 |
| `zg8_review/` | second programs for the stages 1 and 2 in BTM, and 200 complete solutions |
| `btm49_review/`, `merge12_review/` | second programs for the second proof in BTM |
| `obtm54_review/` | second programs for the stages 1 and 2 in OBTM |
| `sstm51_review/` | second programs for the stages 1 and 2 in SSTM, and 516 complete solutions |
| `sstm52_review/` | parts of the recheck of an earlier bound, 52 in SSTM, that other programs still use |
| `boundary_tricks/alt.h`, `halfturn47_review/cube.py` | two files from older parts of the project: a header that `merge12/s12x.cpp` includes, and a cube with 96 stickers for the tests in `btm_compound/` |

Every folder with more than one program has its own `README.md` with results, checks and commands. `data/` holds small lists of results that the checks and the
rechecks read; `MANIFEST.txt` has the SHA-256 of every file.

## How to read the comments and logs

The comments were written during the work, separately for each folder.

- In the folders of the second programs (`*_review/`) "the author" or "the authors" means the writer of the first programs, and "the reviewer" the writer of
  the second ones. "I" and "my" belong to the writer of the file.
- In `obtm54_review/` the words "paper route", `paperB` and `paperC` refer to the preprint of J. Byun from which the plan for OBTM was learned, not to the paper
  in this repository.
- The programs number the metrics: 0 is SSTM, 1 is OBTM, 2 is BTM.
- "Merged stage 3" is stage 3 of the paper. In older parts of the project it was divided into two stages.
- "P12" or `p12` stands for the twelve patterns of Definition 2.6. "Column", "class", "good column" and "certificate" have the same meaning as in the
  paper. `zg8` and `zg9` stand for the columns that are good for 8 or 9 moves.
- "Raw" numbers count states, the others count classes under the symmetries.
- In the logs `$CUBE_DATA` stands for the folder of the large data files, and `$TMPDIR` for the folder for temporary files.

## Building and running

The programs need macOS on Apple Silicon with `clang++`. On other systems small changes are necessary, because they ask the system for their use of memory with
functions of macOS. All of them are single files and are built in the same way:

    clang++ -O3 -std=c++17 -mcpu=native -w -o NAME NAME.cpp

Almost all programs with long searches stop by themselves when they use more memory than a limit, which is at most 7 GB (`stages.cpp` has no limit; it needs
about 3.5 GB). Run only one of the larger ones at a time.

## What was changed for this repository

The programs and logs were copied from the author's working folder. Before the publication they were edited as follows:

- Local paths in programs, scripts, comments and logs were replaced by `$CUBE_DATA`, `$TMPDIR` or paths in this repository. In nine C++ files this changed
  or added the lines that choose the data folder.
- In `paper_combo/pilot/colgood.cpp` two messages name a statement of the paper in place of an internal note.
- Comments and notes were shortened, and references to files that are not published were removed or replaced.
- `paper_combo/run_obtm54.sh`, `paper_combo/pilot/run_btm49.sh` and `paper_combo/pilot/run_sstm51.sh` are new. They put the commands of the first programs
  in order and replace several older scripts.
- `paper_combo/pilot/logs/rowcert_t_SSTM_16_counts.log` is new. It counts the classes and words in the certificate files, which are not in this repository.
- `merge12_review/rerun.sh` was shortened to the steps that the paper needs, and the three scripts that wait for free memory (`ms3_review/waitslot.sh`,
  `sstm51_review/slot.sh`, `zg8_review/runslot.sh`) were simplified.

No other line of code in the C++ files was changed: without comments and spaces all other lines are the same as in the originals. The numbers in the logs
were not touched. The checksums in `MANIFEST.txt` belong to the edited files; `python3 scripts/manifest.py --check`, run from the main folder, compares them.
