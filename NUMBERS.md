# Where every number in the paper comes from

`python3 checks/paper_numbers.py` checks this file: every number in the first column must occur in one of the cited lines
(or be the value of the formula), every column of a layer table must add up, and every number of four or more digits in
`main.tex` must occur here.

How to read the sources:

- `path:12` or `path:12-20` are lines. Paths are relative to `programs/upper/`. Paths that begin with `lean/`, `checks/`, `scripts/`
  or `programs/` are relative to this folder.
- "The text itself" is the cited publication; the script does not check these rows.
- `= ...` is a formula; `C(n,k)` is a binomial coefficient, `f(n)` a factorial, `cat(n)` a Catalan number.
- `tab:s3[2]` means: column 2 of the table with this label in the paper.
- Where two sources are separated by "/", the first is the first computation and the second the recheck.
- "1.4 GB" in the paper is the rounded value of the number given here.

## Bounds (Sections 1 and 11)

| Number | Meaning | Source |
|---|---|---|
| 49 | BTM, `btm_le_49` | `lean/UpperBounds/Main.lean:79` |
| 54 | OBTM, `obtm_le_54` | `lean/UpperBounds/Main.lean:87` / `obtm54_review/README.md:4` |
| 51 | SSTM, `sstm_le_51` | `lean/UpperBounds/Main.lean:124` / `sstm51_review/README.md:1` |
| 52; 17 | SSTM, an earlier version of the argument, with 17 moves for the stages 1 and 2 | `checks/extra_certificates.py:9` |
| 20 | the 3×3×3 cube, cited | the text itself, reference RKDD13 |
| 30; 33; 35 | lower bounds of the lower-bound paper | the text itself, reference SW26 |
| 29; 32; 35 | lower bounds proved in this Lean project | `lean/UpperBounds/Main.lean:149-157` |
| 19 | difference of the bounds in BTM and OBTM | `= 49-30`, `= 54-35` |
| 18 | the same in SSTM | `= 51-33` |
| 57; 8; 13; 16; 20 | OBTM, Chen, 30 September 2013 | the post itself, reference Chen13 |
| 53; 7; 12; 14; 20 | BTM, Rokicki, 3 March 2015 | the post itself, reference RC15 |
| 53; 11; 7; 15; 20 | SSTM, Chen, 9 March 2015 | the post itself, reference RC15 |
| 55; 12; 7; 16; 20 | OBTM, Chen, 7 March 2015 | the post itself, reference RC15 |
| 54 | OBTM, Kuznetsov (user name AnanasClassic), 21 July 2026 | the text itself, reference Kuz26 |
| 7; 11; 6; 12 | the parts of the 18 moves for the stages 1 and 2 in Kuznetsov's proof, which are also ours | the report LOCAL_D18_EXACT_RESULT.md in the repository Kuz26 |
| 53; 51 | OBTM and BTM, Byun, November 2026 | the texts themselves, references Byun26o and Byun26b |
| 52 | SSTM, Byun, 21 November 2026 | the text itself, reference Byun26 |
| 52 | OBTM, Lv, 6 December 2026 | the text itself, reference Lv26 |
| 50 | BTM, Seth, 14 December 2026 | the text itself, reference Seth26a |
| 52 | OBTM, Seth, 20 December 2026, version 2.1 of 21 December | the text itself, reference Seth26b |
| 16 | BTM, the stages 1 and 2 in Seth's proof, the best value published before ours | the summary of the text itself, reference Seth26a |
| 14 | BTM, stage 3 with the compound moves, Lee, 20 December 2026 | the note solver/bt49/tail/README.md in the repository Lee26; `checks/output/lee_words.txt:1` |
| 14 | moves that some states of stage 2 need; Chen avoided them in 2013 by the choice of the names | the post itself, reference Chen13 |
| 3; 4; 8; 9 | OBTM, further goals of stage 1 in Lv's proof: their distances from Chen's goals, and the moves that are enough from them | the text itself, reference Lv26 |
| 1; 8 | the same in Seth's proof | the text itself, reference Seth26b, Proposition 4 |
| 49 | BTM, the plan that was tested but not carried out | the files bt49_gate.json and bt49_sparse_gate.json in the archive of Seth26b, version 2.1 |
| 35; 30; 33 | who published the lower bounds first: Rokicki in 2011 (35), Lee in December 2026 (30, 33) | the texts themselves, references Rok11 and Lee26 |
| 7; 8; 14; 20 | the four stages in BTM | `checks/output/solutions.txt:2` |
| 11; 7; 12; 6; 18; 16 | the stages in OBTM | `obtm54_review/README.md:4`, `obtm54_review/README.md:19-20` |
| 9; 7; 10; 6; 11; 5; 16; 15; 20; 51 | the stages in SSTM: 9 + 7, 7 + 9, 10 + 6 or 11 + 5 moves, then 15 and 20 | `sstm51_review/README.md:33` |
| 9 | axioms used for the three bounds: the theorem on the 3×3×3 cube and eight results of searches | `= 1+2+3+3` |

## The cube and the stages (Sections 2 and 3)

| Number | Meaning | Source |
|---|---|---|
| 96 | places | `= 6*16` |
| 24 | rotations; places in each of the four orbits; wings; centre places | `= 96/4` |
| 7,401,196,841,564,901,869,874,093,974,498,574,336,000,000,000 | positions | `= f(7)*3**6*f(24)*f(24)//f(4)**6` |
| 316,234,143,225 | pairings of the 24 wing places | `= f(24)//(2**12*f(12))`, `checks/output/small_facts_facts.txt:6` |
| 2,048 | legal sets of a pairing | `= 2**11`, `checks/output/small_facts_facts.txt:16` |
| 70 | patterns of a pair on its axis | `= C(8,4)` |
| 12 | patterns in the set 𝒜 | `checks/output/small_facts_facts.txt:9` |
| 12,870 | ways to place one of the other two pairs beside the axis | `= C(16,8)` |
| 1,801,800 | columns | `= C(16,8)*C(8,4)*2` |
| 33 | turns in T33 | `= 3*7+8+4`, `checks/output/small_facts_facts.txt:12` |
| 29 | of these, turns without the compound moves | `= 33-4` |
| 20 | turns in T20 for OBTM and for SSTM | `= 3*4+8` |
| 47 | turns in T47 | `= 33+14`, `checks/output/small_facts_facts.txt:12` |
| 28 | turns in T28 | `= 20+8` |
| 28,165,294,080,000 | states of stage 3 | `= f(12)//2*70*70*12*2`, `merged_stage3.cpp:30` |

## How the searches work (Section 4)

| Number | Meaning | Source |
|---|---|---|
| 48 | symmetries of the cube | `= 24*2` |
| 16 | symmetries that keep the axis 2 | `lean/UpperBounds/SymTables.lean:47`, `checks/output/small_facts_classes.txt:1` |
| 64 | maps of stage 3 and of stage 2 | `lean/UpperBounds/SymTables.lean:82`, `= 16*2*2` |
| 192 | maps of stage 1 | `= 48*2*2` |
| 1,325,171,647,800 | states of stage 1 | `= C(24,8)*C(8,4)*C(16,8)*2` |
| 6,902,491,710 | their classes | `checks/output/small_facts_classes.txt:2`, `paper_combo/logs/s1pt_build.log:26` / `obtm54_review/logs/burnside.log:1` |
| 30,472 | classes of columns | `checks/output/small_facts_classes.txt:3`, `paper_combo/pilot/logs/colgood_btm_8.log:1` / `zg8_review/logs/reach.log:1` |
| 308,880; 5,856 | columns with a pattern in 𝒜, and their classes | `btm49_review/logs/bad_cover_9.log:2`, `checks/output/small_facts_classes.txt:4` |
| 440,113,212,144 | classes of stage 3 | `checks/output/small_facts_classes.txt:6`, `full_run_D15.log:1` |
| 2,704,156 | wing sets | `= C(24,12)` |
| 4,872,348,280,800 | pairs of a wing set and a column | `= C(24,12)*C(16,8)*C(8,4)*2` |
| 208,012 | candidates for the set of the smaller places | `= cat(12)`, `merge12/coverz.cpp:25` |

## Stage 3 (Section 5)

| Number | Meaning | Source |
|---|---|---|
| tab:s3[1] | OBTM, by distance | `full_run_obtm_D16.log:65-127` / `ms3_review/logs/obtm_run.log:370-388`, `sum = 28165294080000` |
| tab:s3[2] | SSTM, by distance | `full_run_sstm.log:3-88` / `ms3_review/logs/sstm_run.log:1257-1275`, `sum = 28165294080000` |
| tab:s3[3] | BTM with 29 turns, by distance | `full_run_D15.log:4-80` / `ms3_review/logs/btm_run.log:1272-1289`, `sum = 28165294080000` |
| tab:s3[4] | BTM with 33 turns, by distance; layers 0 to 10 twice | `btm_compound/logs/full_run_btmc_D14.log:4-79` / `btm49_review/logs/s3_build_33.log:4-25`, `sum = 28165294080000` |
| 16; 15 | maxima in OBTM and SSTM | `full_run_obtm_D16.log:128`, `full_run_sstm.log:88` / `ms3_review/README.md:8-13` |
| 15; 224 | maximum in BTM with 29 turns, and the number of states there | `full_run_D15.log:73-80` / `ms3_review/logs/btm_run.log:1289` |
| 192; 14; 32; 13 | these states with all 33 turns | `btm_compound/README.md:58-62` / `btm49_review/logs/s3_solve_old15.log:4-6` |
| 224; 14 | the same by the first program | `btm_compound/logs/dist33_selftest_224.log:23` |
| 5 | classes of these states | `ms3_review/logs/btm_deepest_orbits.log:6` |
| 10; 14; 11; 15; 13 | the parameters A and L | `merged_stage3.cpp:37-40` |
| 14,999,140; 29,400 | rows and columns of the first program | `btm_compound/logs/verify33_tail.log:2`, `merged_stage3.cpp:31` |
| 2,520; 239,500,800 | rows and columns of the second program | `ms3_review/README.md:96`, `ms3_review/logs/test_index.log:1`, `= f(12)//2` |
| 49 | numbers in the first three columns of tab:s3 that are four times Rokicki's | `checks/output/published_counts.txt:1-3`, `= 17+16+16` |

## Block turns (Section 6)

| Number | Meaning | Source |
|---|---|---|
| 315,612; 6,125 | good columns and their classes | `paper_combo/pilot/logs/colgood_btm_8.log:1-3` / `zg8_review/logs/reach.log:13`, `zg8_review/logs/prove_covered.log:21` |
| 414,403,404,712 | pairs of a wing set and a column within 8 turns | `paper_combo/pilot/logs/s2z_btm_all8.log:18` / `zg8_review/logs/reach.log:11` |
| 2,400 | seconds, the time limit of 40 minutes | `paper_combo/pilot/logs/coverz_desc_btm_8.log:41` |
| 65; 6; 24,276 | bad, undecided and not reached classes | `paper_combo/pilot/logs/coverz_desc_btm_8.log:41` |
| 65 | bad classes confirmed | `zg8_review/logs/prove_bad.log:3` |
| 6 | undecided classes, shown to be good by the second program | `zg8_review/logs/prove_undecided.log:3` |
| 14.80; 99.15 | smallest and largest share of reached wing sets in per cent | `zg8_review/logs/reach.log:14` |
| tab:s1btm[1] | stage 1, classes | `paper_combo/pilot/logs/colgood_btm_8.log:1`, `paper_combo/pilot/logs/build_BTM_zg8.log:5-18` / `zg8_review/logs/table.log:5-12`, `sum = 6902491710` |
| tab:s1btm[2] | stage 1, states | `paper_combo/pilot/logs/build_BTM_zg8.log:5-18` / `zg8_review/logs/table.log:5-12`, `sum = 1325171647800` |
| 1,000,000; 4,000,000; 20,000 | states solved without a table ("about five million") | `zg8_review/logs/ida_million.log:2`, `zg8_review/logs/ida_4million.log:2`, `zg8_review/logs/ida_random.log:2` |
| 3,600; 48 | positions solved completely, longest solution | `zg8_review/README.md:148` |
| 7; 8; 13; 20 | stages of the example in fig:example, 48 moves together | `zg8_review/finish_plain.txt:103` |
| 192; 51,482,970 | arrangements of one pair that need 8 moves, and all | `upper_stages.log:2-3` / `merge12_review/logs/s1_btm_p12.log:1` |
| 7; 1,577,585,295 | maximum for the best pair, over all ways to divide the centre places among the pairs | `merge12_review/logs/s1_btm_p12.log:3-6`, `= f(24)//(f(8)**3*6)` |
| 5,856; 9 | classes good for 9 turns | `merge12/logs/m12_cover_ext47_btm_9.log:2-5` / `btm49_review/logs/bad_cover_9.log:2-3`, `merge12_review/logs/labels_btm47_p12_9.log:8-11` |
| 8 | turns that are not enough for some of them | `merge12/logs/m12_cover_ext47_btm_8.log:2-3` |
| 15,056 | cases before the last move of stage 1 | `btm_compound/logs/count_cases.log:1-3` / `btm49_review/logs/bad_cover_9.log:1` |
| 617,245; 24 | pairings for which 8 turns are not enough, and their cases | `btm_compound/logs/bad12_scan.log:376` / `btm49_review/logs/compare_bad.log:1-6` |
| 572,395 | of these, in one case | `btm49_review/logs/compare_bad.log:4` |
| 882,760 | solutions of 1 + 9 moves | `btm_compound/logs/verify33_cert.log:4` / `btm49_review/logs/cert_prep.log:1`, `btm49_review/logs/cert_union.log:1-7` |
| 29 | moves of the first three stages in the second proof | `= 6+9+14`, `= 6+1+8+14`, `= 6+1+9+13` |

## Outer block turns (Section 7)

| Number | Meaning | Source |
|---|---|---|
| 36 | moves of OBTM | `= 3*4*3` |
| 24; 6 | columns of the targets, and how many are different up to symmetry | `obtm54_review/logs/b7_even6_control.log:3`, `= 12*2` |
| 7; 0 | every target is good for 7 moves | `paper_combo/logs/families_obtm7_long.log:34-43` / `obtm54_review/logs/b7_even7.log:30` |
| 6 | moves that are not enough for any of the six | `obtm54_review/logs/b7_even6_control.log:16` |
| 5 | with the wing sign −1 there are five different columns, and 7 moves are not enough for any of them | `obtm54_review/logs/b7_odd7_control.log:3-14` |
| tab:s1obtm[1] | stage 1, classes | `paper_combo/logs/s1pt_build.log:5-26` / `obtm54_review/logs/s1p_build.log:2-16`, `sum = 6902491710` |
| tab:s1obtm[2] | stage 1, states | `paper_combo/logs/s1pt_rawcheck5.log:3`, `paper_combo/logs/s1pt_build.log:5-26` / `obtm54_review/logs/s1p_build.log:2-16`, `sum = 1325171647800` |
| 17,470; 3,340,416 | classes and states at distance 12 | `paper_combo/logs/s1pt_build.log:24` / `obtm54_review/logs/classes.log:1` |
| 860,329,718 | classes at distance 11 | `obtm54_review/logs/s1p_build.log:13` |
| 2,046 | most wing sets that a certificate leaves out | `paper_combo/pilot/logs/obtm_rv_cert_author_all.log:2` / `obtm54_review/logs/cert_own_1.log:2`, `obtm54_review/logs/cert_own_2.log:2`, `obtm54_review/logs/cert_own_3.log:2`, `obtm54_review/logs/cert_own_4.log:2` |
| 17,470 | classes certified by each of the two programs | `paper_combo/pilot/logs/rowcert_obtm_all.log:386` / `= 4400+4400+4400+4270`, `obtm54_review/README.md:58` |
| 17,470 | certificates of the first program that the second one confirmed, all | `paper_combo/pilot/logs/obtm_rv_cert_author_all.log:1-2` |
| 4,714,093 | words in the certificates of the first program | `paper_combo/pilot/logs/obtm_rv_cert_author_all.log:1` |
| 462 | most words for one class | `paper_combo/pilot/logs/rowcert_obtm_all.log:386` |
| 764 | classes that needed a certificate in the first version of the proof | `paper_combo/logs/rowcert_uncovered.log:52` / `obtm54_review/logs/classes.log:4`, `obtm54_review/logs/cert_author.log:1-2` |
| 17; 53 | what Byun claims for the first two stages, and in all | the text itself, reference Byun26o |

## Comparison with published numbers (Section 10.4)

| Number | Meaning | Source |
|---|---|---|
| 16; 17 | stage 3, Rokicki 2015 | `checks/output/published_counts.txt:1-3` |
| 13; 12 | the first stage: Chen 2015; Kuznetsov 2026 (Seth 2026 has the same numbers) in OBTM; Byun 2026 in SSTM | `checks/output/published_counts.txt:4-7` |
| 56; 13; 8; 14; 48 | stage 3 in BTM with compound moves: Lee's words and their numbers of moves | `checks/output/lee_words.txt:1` |
| 224; 13; 32; 14; 192; 4 | our states; each word solves four of them, and each state is solved by one word | `checks/output/lee_words.txt:2-4` |
| 2 | numbers compared: the states that need 13 and 14 moves | `= 1+1` |
| 7 | wing sets in stage 2, Kuznetsov 2026: six numbers for 6 moves and one for 7 | `= 6+1`, `checks/output/published_counts.txt:8-9` |
| 155,174 | wing sets up to complement that 7 moves reach from every end of the first stage, if the special pair stays on its faces | `checks/output/published_counts.txt:9` |
| 156,350 | the same if the special pair may leave its faces and come back | `paper_combo/logs/families_obtm7_common.log:28` |

## Single slices (Section 8)

The files of the first computation are in `paper_combo/pilot/`.  The recheck is `sstm51_review/`.

| Number | Meaning | Source |
|---|---|---|
| 36 | moves of SSTM | `= 3*4*3` |
| 639,532; 798,664; 965,768; 1,276,408 | wing sets reached with 7 moves | `paper_combo/pilot/logs/famtable_SSTM_7.log:65-81` / `sstm51_review/logs/lemma.log:4` |
| 72; 6; 7 | configurations proved for 7 moves; controls with 6 moves and with the sign −1 | `sstm51_review/logs/lemma.log:4-8` |
| 417,528; 7,686 | columns good for 9 turns, and their classes | `paper_combo/pilot/logs/colgood_sstm_9.log:1-3`, `checks/output/lean_layers_columns.txt:1` / `sstm51_review/logs/z9_read.log:2`, `sstm51_review/logs/z9_prove.log:32` |
| 2,400 | seconds, the time limit of 40 minutes | `paper_combo/pilot/logs/coverz_desc_sstm_9.log:41` |
| 220; 6; 22,560 | bad, undecided and not reached classes | `paper_combo/pilot/logs/coverz_desc_sstm_9.log:41` |
| 220; 6 | the second program: bad classes, and undecided classes that are good | `sstm51_review/logs/z9_unclaimed.log:5` |
| 15.99; 99.90 | smallest and largest share of reached wing sets in the good classes, in per cent | `paper_combo/pilot/logs/coverz_desc_sstm_9.log:1`, `sstm51_review/README.md:100` / `sstm51_review/logs/compare.log:12` |
| 2; 2,048 | legal sets that are reached for the tightest pairings | `sstm51_review/logs/attack_tight.log:1` |
| tab:s1sstm[1] | stage 1, goal (a) | `paper_combo/pilot/logs/build_SSTM_p12_le9.log:4-24` / `sstm51_review/logs/layers_p12.log:3-14`, `sum = 1325171647800` |
| tab:s1sstm[2] | stage 1, goal (b) | `paper_combo/pilot/logs/build_SSTM_zg9.log:5-17` / `sstm51_review/logs/layers_z9.log:4-12`, `sum = 1325171647800` |
| 3,364,183,571 | classes that are not within 9 moves of a target for the first pair | `checks/output/two_routes.txt:3`, `= 3312563294+51620277` |
| 16,027,385 | of these, not settled by case (b) with the first pair | `checks/output/two_routes.txt:9` / `sstm51_review/logs/cover_min.log:17` |
| 16,011,364 | of these, settled with the other two pairs | `= 15446995+564369`, `= 16027385-16021` / `sstm51_review/logs/cover_min.log:17` |
| 16,021; 3,056,832 | classes and states left | `checks/output/two_routes.txt:16`, `paper_combo/pilot/logs/sstm51_extra56.log:12` / `sstm51_review/logs/cover_min.log:18` |
| 16,021 | the same classes in both programs | `checks/output/two_routes.txt:18-19` |
| 10,829; 5,192 | of the classes left, at the distances 10 and 11 from the targets | `paper_combo/pilot/logs/scan2_SSTM16.log:13`, `= 10803+26`, `= 5162+30` |
| 15,965; 963,754 | classes with certificates of the first program, and words in them | `= 9826+977+5162`, `paper_combo/pilot/logs/rowcert_t_SSTM_16_counts.log:11-18` / `sstm51_review/README.md:34` |
| 56; 8,680 | the other classes, and words in the certificates of the second program | `sstm51_review/logs/cert_own.log:6`, `checks/output/extra_certificates.txt:1-3` |
| 972,434 | words in all | `= 963754+8680` |
| 9,852; 977 | classes at distance 10, with words of 10 moves only and with additional words of 11 moves | `= 9826+26`, `paper_combo/pilot/logs/rowcert_t_SSTM_16_counts.log:11-12` |
| 26; 30 | of the 56 classes, at the distances 10 and 11 | `sstm51_review/logs/cert_make.log:5-6` |
| 754; 200 | most words for one class, among the 15,965 and among the 56 | `paper_combo/pilot/logs/rowcert_t_SSTM_16_counts.log:14`, `checks/output/extra_certificates.txt:2` |
| 428,182; 702,056 | smallest number of wing sets reached by a certificate, for the 15,965 and for the 56 classes | `paper_combo/pilot/logs/rowcert_t_SSTM_16_counts.log:15`, `sstm51_review/logs/cert_own.log:7` / `sstm51_review/README.md:34`, `checks/output/extra_certificates.txt:3` |
| 5; 11; 6; 10; 15,965 | the two other routes of the first computation, and the classes that remain with them | `sstm51_review/README.md:32-33` |

## The formal proof and the computations (Sections 9 and 10)

| Number | Meaning | Source |
|---|---|---|
| 922 | lines of `lean/GodsNumber` | `wc lean/GodsNumber/*.lean` |
| 2,441 | lines of `lean/UpperBounds` | `wc lean/UpperBounds/*.lean` |
| 58; 3.75 | a complete build of the Lean project: seconds; memory of all processes in GB, without the shared files of Mathlib | `checks/output/lean_build.txt:1` |
| 200 | complete solutions in BTM played by `solutions.py` | `checks/output/solutions.txt:1`, `zg8_review/logs/finish_replay.log:1` |
| 516 | complete solutions in SSTM played by `solutions.py` | `checks/output/solutions.txt:4`, `sstm51_review/logs/replay.log:1` |
| 20 | random pairings in `small_facts.py` | `checks/output/small_facts_facts.txt:16` |
| 43,252,003,274,489,856,000 | order of the group in `cube3_order.py` | `checks/output/cube3_order.txt:1`, `= f(8)*3**7*f(12)*2**11//2` |
| 1,500; 7; 8; 14; 20; 47 | tab:replays, first row | `zg8_review/logs/finish_replay_all_random.log:1-2` |
| 1,500; 7; 8; 14; 20; 48 | tab:replays, second row | `zg8_review/logs/finish_replay_all_deep.log:1-2` |
| 600; 0; 8; 13; 20; 41 | tab:replays, third row | `zg8_review/logs/finish_replay_all_hard.log:1-2` |
| 80 | random moves of the first row | `zg8_review/README.md:101` |
| 154; 15; 14; 20; 48 | tab:replays, SSTM, random positions, case (a) | `sstm51_review/logs/replay.log:4`, `checks/output/solutions.txt:7` |
| 46; 15; 14; 20; 49 | tab:replays, SSTM, random positions, case (b) | `sstm51_review/logs/replay.log:5`, `checks/output/solutions.txt:8` |
| 60; 16; 14; 20; 50 | tab:replays, SSTM, only case (b) | `sstm51_review/logs/replay.log:6`, `checks/output/solutions.txt:9` |
| 200; 16; 14; 20; 50 | tab:replays, SSTM, case (c) | `sstm51_review/logs/replay.log:2`, `checks/output/solutions.txt:5` |
| 56; 16; 14; 20; 50 | tab:replays, SSTM, case (c), the 56 classes | `sstm51_review/logs/replay.log:3`, `checks/output/solutions.txt:6` |
| 516 | positions in SSTM, and changed solutions that were rejected | `= 154+46+60+200+56`, `sstm51_review/logs/replay.log:7` |
| 4,770 | compound moves in the solutions | `zg8_review/README.md:164` |
| 158,274; 316,548 | controls with a move left out, or made with another angle | `zg8_review/README.md:173` |
| 5 | solutions of 48 moves, and none of 49 | `zg8_review/README.md:150-155` |
| 66 | positions in OBTM played through three stages | `= 8+4+10+6+8+8+4+4+4+4+6`, `obtm54_review/README.md:75` |
| 870 | further positions played through two stages | `= 120+250+250+250`, `obtm54_review/README.md:82` |
| 18 | GB that the files listed in `DATA.md` take up | `= round(18.29)`, `checks/output/generated.txt:2` |

### Times and memory (tab:programs)

The first column gives the values of the log files; the table of the paper rounds them.

| Seconds; GB | Meaning | Source |
|---|---|---|
| 1,760; 5.70 | stage 3, BTM, first program: 29 min | `full_run_D15.log:80` |
| 9,713; 4.33 | stage 3, OBTM, first program: 162 min | `full_run_obtm_D16.log:128` |
| 5,624; 2.38 | stage 3, SSTM, first program: 94 min | `full_run_sstm.log:88` |
| 58; 6.64; 1.5; 6.77; 4.70 | stage 3, second program: 58 min in BTM, 1.5 h in OBTM and SSTM | `ms3_review/README.md:66-68` |
| 30; 1.75 | the 224 states, first program | `btm_compound/logs/dist33_selftest_224.log:23` |
| 14; 1; 3; 1.19 | the 224 states, second program: 18 s together | `btm49_review/logs/s3_build_29.log:23`, `btm49_review/logs/s3_old15.log:5`, `btm49_review/logs/s3_solve_old15.log:6` |
| 72; 5.71; 2,400 | good columns in BTM, first program: 41 min | `paper_combo/pilot/logs/s2z_btm_all8.log:18`, `paper_combo/pilot/logs/coverz_desc_btm_8.log:41` |
| 347; 1.79; 946; 1.86 | good columns in BTM, second program: 22 min | `zg8_review/logs/reach.log:15`, `zg8_review/logs/prove_covered.log:21` |
| 75; 3.21 | stage 1 in BTM, first program | `paper_combo/pilot/logs/build_BTM_zg8.log:28`, `paper_combo/pilot/logs/build_BTM_zg8.log:6` |
| 54; 1.88 | stage 1 in BTM, second program | `zg8_review/logs/table.log:15` |
| 5; 0.17 | best pair, second program | `merge12_review/logs/s1_btm_p12.log:7` |
| 137; 5.70; 100; 0.87 | columns good for 9 turns, first program: 4 min | `merge12/logs/m12_s2z_ext47_btm.log:17`, `merge12/logs/m12_cover_ext47_btm_9.log:5` |
| 170; 1.42; 52; 1.00 | columns good for 9 turns, second program: 4 min | `btm49_review/logs/s2_table.log:12`, `btm49_review/logs/bad_cover_9.log:3` |
| 80; 5.8 | last move, first program: about 80 min | `= round(29+2+0.15+0.33+27+8+0.35+0.5+0.1+5+1+5+2)`, `btm_compound/README.md:100-116` |
| 146; 102; 112; 99; 105; 98; 102; 106; 436; 5.82; 5; 6 | last move, second program: 22 min | `btm49_review/logs/bad_list_0.log:14`, `btm49_review/logs/bad_list_1.log:13`, `btm49_review/logs/bad_list_2.log:8`, `btm49_review/logs/bad_list_3.log:11`, `btm49_review/logs/bad_list_4.log:8`, `btm49_review/logs/bad_list_5.log:9`, `btm49_review/logs/bad_list_6.log:9`, `btm49_review/logs/bad_list_7.log:9`, `btm49_review/logs/s3_groups.log:18`, `btm49_review/logs/cert_prep.log:3`, `btm49_review/logs/cert_union.log:7` |
| 100; 0.43 | targets in OBTM, first program | `paper_combo/logs/families_obtm7_long.log:44` |
| 123; 0.46 | targets in OBTM, second program | `obtm54_review/logs/b7_even7.log:30` |
| 158; 1.79 | stage 1 in OBTM, first program | `paper_combo/logs/s1pt_build.log:41` |
| 216; 1.83 | stage 1 in OBTM, second program | `obtm54_review/logs/s1p_build.log:17` |
| 370; 2.07 | certificates in OBTM, first program | `paper_combo/pilot/logs/rowcert_obtm_all.log:386`, `paper_combo/pilot/logs/rowcert_obtm_all.time:1-2`, `= round(2067087360/10**9,2)` |
| 221; 222; 255; 245; 0.15 | certificates in OBTM, second program: 16 min | `obtm54_review/logs/cert_own_1.log:2`, `obtm54_review/logs/cert_own_2.log:2`, `obtm54_review/logs/cert_own_3.log:2`, `obtm54_review/logs/cert_own_4.log:2` |
| 48; 0.27 | targets in SSTM, first program | `paper_combo/pilot/logs/famtable_SSTM_7.log:82` |
| 43; 0.14 | targets in SSTM, second program, with both controls | `sstm51_review/logs/lemma.log:8-9` |
| 43; 5.65; 2,400 | columns good for 9 turns, first program: 41 min | `paper_combo/pilot/logs/s2z_sstm_all9.log:20`, `paper_combo/pilot/logs/coverz_desc_sstm_9.log:41` |
| 1,704.9; 0.58 | columns good for 9 turns, second program: 28 min | `sstm51_review/logs/z9_prove.log:32` |
| 93; 41; 2.52; 2.53; 134 | stage 1 in SSTM, first program: 134 s together | `paper_combo/pilot/logs/build_SSTM_p12_le9.log:41`, `paper_combo/pilot/logs/build_SSTM_zg9.log:29`, `= 93+41` |
| 44; 28; 2.04; 72 | stage 1 in SSTM, second program: 72 s together | `sstm51_review/logs/layers_p12.log:15`, `sstm51_review/logs/layers_z9.log:13`, `= 44+28` |
| 280; 1.85 | scan in SSTM, first program with exactly the two routes | `checks/output/two_routes.txt:17` |
| 34; 2.04 | scan in SSTM, second program | `sstm51_review/logs/cover_min.log:18` |
| 1,971; 2.03 | certificates in SSTM, first program: 33 min for 15,965 classes | `= 547+487+468+469`, `paper_combo/pilot/logs/rowcert_t_SSTM_16_chunk_aa.log:239-241`, `paper_combo/pilot/logs/rowcert_t_SSTM_16_chunk_ab.log:239`, `paper_combo/pilot/logs/rowcert_t_SSTM_16_chunk_ac.log:239`, `paper_combo/pilot/logs/rowcert_t_SSTM_16_chunk_ad.log:237` |
| 9; 2.01 | the same for the other 56 classes | `paper_combo/pilot/logs/sstm51_extra56.log:31` |
| 1,134.1; 76.5; 6.5; 1.51 | certificates in SSTM, second program: 20 min for the check, for its own certificates and for their check | `sstm51_review/logs/cert_check.log:48`, `sstm51_review/logs/cert_make.log:10`, `sstm51_review/logs/cert_own.log:7` |

## Appendix A

| Number | Meaning | Source |
|---|---|---|
| tab:s2[1] | stage 2 in BTM, by distance | `merge12/logs/m12_s2z_ext47_btm.log:2-17` / `merge12_review/logs/layers_btm47.log:3-18`, `sum = 4872348280800` |
| tab:s2[2] | stage 2 in SSTM, by distance | `merge12/logs/m12_s2z_sstm_all.log:2-32` / `merge12_review/logs/layers_sstm43.log:3-20`, `sum = 4872348280800` |
