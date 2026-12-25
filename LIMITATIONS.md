# Limitations and open points

This file lists what the proof takes for granted, what was tested only in part, and where a critical reader should look first. The numbers of statements,
sections and tables are those of the paper.

**Nothing in this list is known to make one of the bounds 49 (BTM), 51 (SSTM) and 54 (OBTM) false.**

## What the bounds rest on

1. **The searches are not verified formally.** Eight of the nine axioms behind the bounds are results of C++ programs. Lean checks only what follows from
   them. For the three axioms on stage 3 (`btm_stage3`, `obtm_stage3`, `sstm_stage3`) no short certificate is known: a reader who does not trust the log
   files has to repeat a search of half an hour to three hours. `lean/FUTURE.md` is a plan for checking the other computations in Lean.
2. **The second programs are separate, but they come from the same project.** Each was written after the first one, with the help of AI, and its author
   knew the first program. They differ in the model of the cube, the numbering, the use of symmetry and the algorithms (Section 10.2). There is some evidence
   from outside: numbers that Rokicki, Chen, Kuznetsov, Byun, Seth and Lee published agree with ours (`checks/published_counts.py`, `checks/lee_words.py`).
   They cover stage 3 in all three metrics, the first stage in OBTM, and case (a) in SSTM. We know of no published numbers for the good columns, stage 1 in BTM,
   case (b) in SSTM, the compound moves in stage 2, and the certificates.
3. **One compiler and one computer.** Everything was built with Apple's clang and run on one Apple M4.
4. **The step from a program to its axiom is not formalised.** The axioms speak about every state and every pairing of the wings. The programs run through
   classes of states and through sets of wing places. Propositions 3.2, 4.3, 4.4 and 4.5 justify this, and they are proved in the text only. That every state
   is equivalent to one on the list of a program is tested only by the numbers of classes (Burnside's lemma, `checks/small_facts.py`). Lean proves that all
   notions in the axioms are invariant under the symmetries that the programs use, but not that the programs implement these symmetries correctly.
5. **Some axioms join several computations.** These are `btm_stage1`, `obtm_stage1`, `sstm_stage1` and `btm2_last_move`. The sets that connect the computations,
   for example the 6,125 classes of good columns, do not occur in the Lean files; the axioms say instead "within 7 moves of a column that is good for 8 turns".
   The comment at each axiom names all computations behind it.
6. **The margin of the good columns in SSTM is small.** In at least five of the 7,686 classes there are pairings with only 2 of their 2,048 legal sets
   within 9 turns, so even a small error in the reached sets could make the result wrong. Two things speak against such an error: both programs find the same
   shares of reached sets for the 7,912 classes that were decided, and a separate search attacked the 40 tightest classes and found no pairing
   with fewer than 2 (`programs/upper/sstm51_review/README.md`).
7. **The bound 20 for the 3×3×3 cube is cited** and was not computed again.
8. **Solutions of complete positions are samples:** 3,600 in BTM and 516 in SSTM. In OBTM the last stage was not solved; it was only checked that a solvable
   3×3×3 cube is left. This repository contains no solutions for OBTM, so `checks/solutions.py` tests the Lean definitions with solutions in BTM and SSTM only.
   (The definitions of the stages are the same in all metrics; only the sets of moves differ.)

## Runs, versions and files

9. **Long scripts were not run from beginning to end.** The steps of `obtm54_review/run_all.sh` and `sstm51_review/run_all.sh` were run one by one, each
   with its log file; for `zg8_review/rerun.sh` this is not recorded. The scripts for the first programs, `run_obtm54.sh`, `run_btm49.sh` and `run_sstm51.sh`,
   were put together for this repository. Their commands and settings are those of the runs in the logs, but none of them was run as a whole.
10. **Two runs used an earlier version of a program.** The 7,686 good columns in SSTM were proved with a version of `programs/upper/sstm51_review/pairs.h` that
    lacked a later short cut; the final version was run on every tenth class (769 classes) and agrees. `full_run_D15.log`, the first search of stage 3 in BTM,
    was made with an earlier version of `merged_stage3.cpp`; the second program and Rokicki's numbers agree with this log.
11. **The files were edited for publication, and the long searches were not repeated afterwards.** Local paths were replaced, and comments and notes were shortened.
    `programs/README.md` lists the changes. Apart from the lines that choose the data folder and two messages, the C++ code is the same as in the runs.
12. **The large data files are not public** (about 18 GB, `DATA.md`). They can be made again. The certificates of the second program for OBTM were not
    kept; finding them again takes 16 minutes.
13. **Remark 5.3 rests on a single run.** The direct search of stage 3 with all 33 turns was made with one program only. This concerns the distances 11 to 14 in
    the last column of Table 4. No bound depends on it.

## Earlier work

14. **The bound 54 in OBTM is not new**, and lower values have been claimed for this metric: 53 by Byun, and 52 by Lv and by Seth. The bounds 49 in BTM and 51
    in SSTM are lower than all bounds that we found until 24 December 2026. We searched the forum of the first proofs, arXiv, Zenodo and GitHub; the forum speedsolving.com could be
    read only in part. Others work on 49 in BTM, too: Lee published the stage 3 that it needs first, and Seth has tested plans for the stages 1 and 2.
15. **The preprints of others were read for their methods and numbers.** We did not check their proofs, and no bound of the paper depends on them.
16. **Web sources may change.** The paper cites a forum, repositories and preprints; versions and dates are in `refs.bib`.
