# Independent review of "stages 1 + 2 ≤ 15 by one route" (zg8, BTM)

The second programs for Computations 6.1 and 6.2 of the paper, 24 December 2026. All code here is new. From the first programs (`../paper_combo/pilot/`;
their writer is "the author" below) I used the class file, as the list of candidates, and the good table, only to compare. They were read, not run.

**The claim.** Every position of the 4×4×4 reaches the start set of merged stage 3 within 15 block turns:
stage 1′ (at most 7) brings one FIXED colour pair onto an axis so that its column is "good at depth 8", then stage 2 (at most 8, 47 moves).

## Verdict: HOLDS

| Point | Verdict | Evidence | Kind |
|---|---|---|---|
| 1. Definitions fit together | **HOLDS** | own geometry from 96 stickers; the end states of stage 2 are exactly the starts of merged stage 3 in `../btm49_review/s3model.h` | exact |
| 2. List of good columns | **HOLDS** | own reach sets for all 30,472 column classes; own complete search over all wing pairings for each of the 6,125 classes: none has a bad pairing | exact |
| 3. Diameter 7 | **HOLDS** | own full table: all 1,325,171,647,800 raw states are within 7; every layer equals the author's | exact |
| 4. Composition 7 + 8 | **HOLDS** | follows from 2 and 3; 3,600 full positions replayed on a second, separate sticker model | proof + samples |

Together with merged stage 3 ≤ 14 (checked in `../btm49_review`) and 3×3×3 ≤ 20 this gives **BTM ≤ 7 + 8 + 14 + 20 = 49**.

## What is proved, what is sampled, what is assumed

**Proved by complete computation, with my own code only**
- For each of the 6,125 classes: no wing pairing has all its 2,048 legal labellings outside the set reached within 8 moves.
- Every state (pair A, its first colour, pair B, wing parity) is within 7 block turns of the goal made from these classes.
- Hence stages 1 + 2 ≤ 15 for every position. The author's files are not needed for this, except as a list of candidates.

**Samples (extra checks, not part of the proof)**
- 24,000 table distances against an IDA* without table and without symmetry, among them 4,000 states at distance 7: all equal.
- Distances of 5,020,000 random states by the same IDA*: none needs more than 7.
- 3,600 replays on stickers; attacks on 600 good classes.

**Assumed**
- Merged stage 3 ≤ 14 with 33 moves, and 3×3×3 ≤ 20: not part of this review.
- Compilers, hardware and my programs work as intended. The tests below are aimed at the last point.

## 1. Definitions (`check_geom.cpp`)

- **Moves.** 63 block turns. The four extra stage 2 moves (R L′, R′ L, U D′, U′ D) are one block turn of the two middle layers plus a turn of the
  whole cube, on all 96 stickers. So each costs 1.
- **The 47 moves are complete.** 376 pairs (block turn, turn of the cube) keep the F/B centre spots on F/B. All of them are a stage 2 move followed by a turn that keeps F/B.
- **Same objects as the author.** Exactly one numbering of the places matches all 63 moves of `../up4.h`. Under it LOW, the wing pairs, the axes, the 12
  patterns and the 43 + 4 stage 2 moves agree. The same holds for `../btm49_review/geo.h`.
- **Hand-off.** Stage 2 ends with the low wings on LOW or HIGH, pair B on R/L or U/D, a pattern among the 12, even wing parity. Each of the four types is a
  start of merged stage 3 after a turn of the cube and an exchange of all 12 names. The matching P of stage 3 is even exactly when the wing parity is 0: with the low
  wings on LOW the wing permutation splits into two permutations of 12, and P is one after the inverse of the other (also tested on 200,000 pairings).
- **Exactly the start set.** Nothing else is demanded of a start: 12!/2 matchings × 70 × 70 × 12 patterns × 2 = 28,165,294,080,000 states, the number that merged stage 3
  covers completely (`../full_run_D15.log`).
- **Turns of the cube cost nothing**: all 48 symmetries are even on the wing places and keep the good list.

## 2. The good columns (`reach.cpp`, `prove.cpp`)

- **Reach sets.** Ball of radius 5 around the 48 goals by plain search over raw states, then all words of at most 3 moves. In all 414,403,404,712 raw states lie
  within 8 moves, 17.221027% of the start states. Both equal the author's figures. For all 6,196 classes in that file the number of wing sets is the same.
- **Labelling test.** A position with wing pairing M and parity p has 2,048 legal labellings. The search fixes the pairs of M one by one and keeps, for the places
  left, which half-size sets stay unreached for every choice in the fixed pairs, separately for even and odd choices. It cuts only when fewer
  sets are left than a bad pairing must have. Every hit is confirmed from the definition, all 2,048 labellings.
- **Result.**

  | Author's verdict | Classes | My complete search |
  |---|---|---|
  | covered (the good list) | 6,125 | all 6,125 without a bad pairing |
  | bad | 65 | all 65 have a bad pairing, written out in `prove_bad.txt` |
  | undecided (counted as not good) | 6 | all 6 without a bad pairing |

  1.47·10¹¹ nodes for the 6,125 classes, 946 s on 8 threads. No class was left open.
- **Untested means bad.** The author's table holds 315,612 raw columns, exactly those of the 6,125 classes. The 24,347 others (bad, undecided, untested) are not in it.
- **Tests of the search** (`logs/prove_test_*.log`, `logs/prove_compare.log`): equal to brute force over all pairings on 720 random nodes with 6 to 12 free places; 12 planted pairings on 24
  places found and nothing else, not reported once two legal sets are in reach or with the other parity; 18 pairings made bad inside six real good classes, all found; the fast version
  visits the same nodes at every depth as the simple one, also on eight real classes.
- **Attack** by annealing over pairings (`attack.cpp`). Control: it finds a bad pairing in 35 of the 65 bad classes. On 600 good classes (the 300 with the smallest shares
  and 300 random ones) the smallest number of legal labellings within 8 is 8, never 0.

## 3. The diameter (`table.cpp`, `ida.cpp`)

Rows are the 8 spots of pair A up to the 48 symmetries. Each layer is pulled from the last one over all 63 turns, with two full tables.

| d | classes | raw states |
|---|---|---|
| 0 | 6,125 | 946,836 |
| 1 | 30,281 | 5,398,452 |
| 2 | 687,621 | 130,846,056 |
| 3 | 13,733,574 | 2,630,421,240 |
| 4 | 224,907,699 | 43,162,918,704 |
| 5 | 2,246,606,520 | 431,294,304,240 |
| 6 | 4,193,305,980 | 805,091,724,768 |
| 7 | 223,213,910 | 42,855,087,504 |
| all | 6,902,491,710 | 1,325,171,647,800 |

- All 16 numbers equal the author's. The goal was made from my own proved list (`prove_covered.txt`), not from the author's file.
- **Random states against these shares** (chi square, IDA* only): 20,000 states 11.1 with 4 degrees of freedom, 1,000,000 states 13.3 with 5, 4,000,000 states 2.4 with 5.
  The first two were on the high side (p about 0.02 each), so I ran the third. It fits: 129,387 states at distance 7, expected 129,357.
- Distances of 500,000 random images under symmetries and exchanges of colours: unchanged.

## 4. Replays (`solve.cpp`, `replay.py`)

`solve.cpp` finds the turns. `replay.py` shares no code with it: it plays them on 96 coloured stickers, plays each compound as block turn + turn of the cube,
counts, and reads the start set of merged stage 3 off the stickers.

| Positions | Number | Most turns (stage 1′ / stage 2 / together) |
|---|---|---|
| 80 random block turns | 1,500 | 7 / 8 / 14 |
| stage 1′ distance 7, random wings | 1,500 | 7 / 8 / 15 |
| hardest pairings found by the attack, at the start of stage 2 | 600 | 0 / 8 / 8 |

- All 3,600 end in the start set. Without its last move, every one of them is refused, as it must be, because the solutions are shortest over all labellings.
- The last two rows are positions put in place. The group order (`reachable.py`) shows that all such positions occur on a real cube.

## 5. Two details (neither touches the result)

- The lowest share of a covered class is 14.80% (14.8025%). The 14.87% in the author's log `coverz_desc_btm_8.log` is only its last progress line.
- The 6 classes left undecided by the author are good as well. Leaving them out is safe.

## Files

| File | Purpose |
|---|---|
| `geom.h`, `check_geom.cpp` | cube from stickers; point 1 |
| `stage2.h`, `reach.cpp` | columns, ball, reach sets; comparison with the author's files |
| `pairing.h`, `pairfast.h`, `prove.cpp`, `lists.py` | complete search over wing pairings, tests, comparison of verdicts |
| `stage1.h`, `table.cpp` | stage 1′ table |
| `goodlist.h`, `ida.h`, `ida.cpp` | IDA* on raw states |
| `attack.cpp` | annealing over pairings |
| `solve.cpp`, `replay.py`, `reachable.py` | full positions |
| `runslot.sh`, `rerun.sh` | wait until enough memory is free; everything again |
| `logs/` | output of the runs quoted here |

Data (about 0.3 GB): `$CUBE_DATA/zg8_review`. `prove_covered.txt` holds one line per class; SHA-256 of its columns 1, 2, 3, 4, 6 sorted by class:
`fcd8c024f0d70bb9b13cad44e22b45b0c75b337c02fe5dc4a28688cb2c1d24ba`.

**Rerun:** `./rerun.sh`, or single steps, for example `./rerun.sh build table ida`. Only `prove` is long (16 minutes on 8 threads, 1.9 GB). The table takes under 2 minutes and 1.9 GB on 4 threads.

---

# Follow-up (2026-12-24): replays taken on to the solved cube

Added after the review; everything above is unchanged. The replays above stop at the start of merged stage 3. Here they go on through stage 3 (33 moves) and the 3×3×3
to a solved cube, with my own solvers and checked on my sticker model.

**Result: all 200 selected positions are solved, none was left open. The longest solution has 48 block turns; the bound is 49.** The solvers were fast enough to take all
3,600 replays to the end as well, with the same outcome.

| Positions | Solved | Most turns: stage 1′ / stage 2 / stage 3 / 3×3×3 | Longest total |
|---|---|---|---|
| the 200 | 200 | 7 / 8 / 13 / 20 | 48 |
| – 100 random | 100 | 7 / 7 / 13 / 20 | 46 |
| – 60 deep (stage 1′ distance 7) | 60 | 7 / 8 / 13 / 20 | 48 |
| – 40 hard (start at stage 2) | 40 | 0 / 8 / 13 / 20 | 41 |
| all 3,600 | 3,600 | 7 / 8 / 14 / 20 | 48 |

**Total lengths** (number of positions):

| Total | ≤ 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| the 200 | 0 | 3 | 7 | 22 | 10 | 10 | 25 | 43 | 40 | 26 | 12 | 2 |
| all 3,600 | 37 | 106 | 197 | 219 | 66 | 111 | 306 | 576 | 894 | 790 | 293 | 5 |

The totals up to 41 are nearly all hard positions, where stage 1′ has nothing to do.

**Selection of the 200**, fixed before solving: the first 100 lines of `sol_random.txt`; from `sol_deep.txt` the 4 positions with 7 + 8 = 15 and the first 56 others; the
first 40 lines of `sol_hard.txt` with a stage 2 of 8.

## Every compound is one block turn

- The 200 solutions contain 293 compounds (R L′, R′ L, U D′, U′ D): 125 in stage 2 and 168 in stage 3. All 3,600 contain 4,770 (2,199 and 2,571).
- Each was played as one turn of the two middle layers followed by a turn of the whole cube, and compared with turning both outer layers.
- **Stronger check.** Every solution was also rewritten as one plain list of block turns of one layer or two adjacent layers, with no turn of the whole cube in it. Played
  alone, each list solves its start position, and its length is exactly the sum of the four stages. The lists are in `finish_plain.txt`.

## How it was checked (`finish_replay.py`, `finish_grid.py`)

- Stage 3 uses only its 33 moves, at most 14, and never leaves the start set. It ends with six faces of one colour and all wings paired.
- The last stage uses only single outer layers. The end is the solved cube in one of its 24 positions.
- **Spoilt solutions.** In all 3,600, every single move was left out once (158,274 cases) and turned by each other amount (316,548 cases). None of these solves the cube.
- **Rule breaks** are refused as well, for example an inner turn and back during the 3×3×3 stage, where the cube still ends solved.
- **Third cube.** `finish_grid.py` holds the cube as six 4×4 grids and shares no code with the other two models. For all 1,500 scrambled positions, scramble + plain list
  gives the solved cube.

## The solvers (`finish.cpp`)

- **Stage 3** (`finish3.h`): IDA*. The lower bound is the larger of two exact distances: wing pairing alone (12!/2 = 239,500,800 entries, longest 12) and centres with parity
  alone (117,600 entries). The solutions are shortest for their start. No search was too slow: 4.4 seconds at most.
- **Tests.** The layers 0 to 6 around the 4 goals equal the published ones (last: 8,123,724 states); for the other type of start I compared 0 to 5. All 3,900 searches from known
  distances are right. Lengths of 1,000 random states fit the published shares (chi square 0.9 with 3 degrees of freedom).
- **Length 14 occurs.** 4 of the 3,600 positions need 14 moves in stage 3; the published share predicts 4.1.
- **3×3×3** (`cube3.h`): two phases. It stops at the first solution with at most 20 turns, so that part and the totals are not shortest.

## What this does and does not show

- It shows on real cases that the stages fit together: every stage 3 end was a legal 3×3×3, and the counting of moves is right.
- It is a sample. The bounds 14 and 20 for all positions still rest on the complete stage 3 computation and on the known result for the 3×3×3.

## Files and rerun

| File | Purpose |
|---|---|
| `finish3.h`, `cube3.h`, `finish.cpp` | solvers and their tests |
| `finish_replay.py`, `finish_grid.py` | checks |
| `finish_solutions.txt` | the 200 solutions, stage by stage |
| `finish_plain.txt` | the same as plain lists of block turns |
| `finish_geometry.txt` | coordinates of the place numbers |
| `finish.sh` | rerun |
| `logs/finish_*.log` | output of the runs quoted here |

- `./finish.sh check`: only the checks, needs only Python and this folder (6 seconds).
- `./finish.sh`: tests, the 200 positions, checks (about 20 seconds on a quiet machine, under 1 GB).
- `./finish.sh all`: the same with all 3,600 (2 minutes).

In the data folder: `finish_random.txt`, `finish_deep.txt`, `finish_hard.txt` (all 3,600 solutions) and `pairdist.bin` (120 MB, is made again if missing).
