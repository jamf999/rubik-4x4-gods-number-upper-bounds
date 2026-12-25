# BTM merged stage 3 with the compounds R L′, R′ L, U D′, U′ D at cost 1

Computed on 24 December 2026 on an Apple M4 (10 cores, 16 GB), next to other jobs. The results were computed again with other programs in
[`../btm49_review/`](../btm49_review/README.md). In the paper: Computations 5.2 and 6.6, Remark 5.3. Nothing here is proven in Lean.

## Result

| Question | Answer | Status |
|---|---|---|
| Which block turns become new moves of merged stage 3 after a regrip? | exactly four: R L′, R′ L, U D′, U′ D | computed, all cases tried on stickers |
| Maximum depth D′ of merged stage 3 with these 33 moves | **14** (15 without them) | computed, full search |
| Bound without any trick: 7 + 9 + 14 + 20 | **BTM ≤ 50** | follows from D′ = 14 |
| Does the last-move trick at the end of stage 2 save a move, as it did at depth 15? | **no**: 18.2 % of the depth-14 states are joined to another one | computed |
| Do the endings of stage 1 and stage 2 together save a move? | **yes**: stages 1 + 2 + 3 never need more than 29 moves | computed, all cases |
| Bound: 29 + 20 | **BTM ≤ 49** | computed; recheck in `../btm49_review/` |

## 1. The compounds (`compounds.py`, 2 s)

R L′ is one block turn: turn the two inner layers together (against the direction of R), then turn the whole cube like R. The regrip is free.

All 63 block turns were tried with all 24 regrips on 96 stickers.

- 33 block turns keep the space of merged stage 3 (wings low/high, U/D, R/L and F/B centres on their faces, the 12 F/B patterns, even matching):
  the 29 moves of H2 and the four compounds. Each compound has one regrip that gives R L′, R′ L, U D′ or U′ D.
- R2 L2, U2 D2 and F2 B2 already cost 1 with the old moves (inner double half turn, then a half turn of the cube).
- F B′ and the like are not usable: they break the 12 F/B patterns.
- No product of moves on one axis is cheaper with block turns outside the 33, so nothing else is missing on that side.
- The block turn of a compound moves no corner, and the matching stays even. The regrip turns the whole cube, so the frame that stage 4 sees is a
  reduced, solvable 3×3×3 in all cases tried (600 cubes).
- 300 random walks with 4,903 compounds, played as block turn + regrip, agree with R L′ and so on on all 96 stickers.
- `check_moves.cpp` prints what the solver's 33 moves do to 1,650 random states; `compounds.py moves` repeats every one of them on sticker cubes.

## 2. The full search (`../merged_stage3_btmc.cpp`, 29 min, 5.8 GB of memory, 4.4 GB of disk)

A copy of `../merged_stage3.cpp` with four more moves. All 28,165,294,080,000 states are reached; the maximum depth is **14**.

| Depth | States | | Depth | States |
|---|---|---|---|---|
| 0 | 4 | | 8 | 1,582,278,324 |
| 1 | 12 | | 9 | 20,834,004,380 |
| 2 | 228 | | 10 | 255,129,104,960 |
| 3 | 2,992 | | 11 | 2,549,899,099,380 |
| 4 | 41,320 | | 12 | 13,887,737,605,312 |
| 5 | 582,836 | | 13 | 11,417,898,740,608 |
| 6 | 8,123,724 | | **14** | **32,090,243,456** (0.114 %) |
| 7 | 114,252,464 | | | |

- Symmetry: the 16 × 4 symmetries of the old search also permute the 33 moves (a mirror sends R L′ to R′ L; the R/L and U/D axes are swapped by
  others). The program checks this for every move and every column.
- The 224 old depth-15 states now need 14, 14, 14, 14 and 13 moves (one number per class). Of 8 old depth-14 examples, 7 need 13 and one needs 12.

## 3. The last-move trick alone fails (`verify33 halfturns`, 20 s)

The trick needs that no F/B block half turn joins two states at depth 14. Share of the depth-14 states that are joined to another one:

| Half turn of the F/B layers | 0 or 3 (F2, B2) | 0-1 or 2-3 (Fw2, Bw2) | 1 or 2 | 1-2 |
|---|---|---|---|---|
| Joined | 3.91 % | 2.66 % | 2.83 % | 5.41 % |

81.75 % of the depth-14 states are joined to none, 18.25 % to at least one. **FAIL**, so this alone leaves the bound at 50.

## 4. Stages 1 + 2 + 3 within 29 moves

Every position has a stage 1 of at most 7 moves, a stage 2 of at most 9 and a stage 3 of at most 14: 30 in all. One move is saved in each case:

1. Stage 1 takes at most 6 moves: 6 + 9 + 14 = 29.
2. Stage 1 takes 7 moves. Let P be the position before the last one. P can reach the end of stage 1 with 6 different last moves (up to turns of the cube
   that keep the F/B axis). If one of these endings, with one of the 2,048 legal wing labellings, has a stage 2 of at most 8 moves: 7 + 8 + 14 = 29.
3. Otherwise P is called *bad*. Then one of the endings and labellings has a stage 2 solution of 9 moves that ends at a stage 3 start within 13
   moves: 7 + 9 + 13 = 29.

Case 3 is a finite check, because stage 2 sees little of the cube: the spots of the F/B colours and which of them have colour B, the spots of the U/D
colours, the wing parity, and the pairing of the wings.

- **All bad positions** (`bad12.cpp`). Without the pairing there are 15,056 cases up to the 48 symmetries of the cube, the exchange of B and F, and the
  exchange of the U/D and R/L colours. They stand for all 102 × 12,870 × 2 possibilities one move before the end of stage 1. For each case the program
  lists every pairing of the wings that is bad. **Result: 617,245 bad positions in 24 of the 15,056 cases**; one
  case holds 572,395 of them.
- **Every bad position is settled** (`rescue.cpp`). Stage 3 sees more than stage 2, so each listed position stands for 39,200 variants: which 4 of
  the U/D spots are D-coloured (70), which 4 of the R/L spots are L-coloured (70), the parity of edges against corners (2), and the two exchanges
  above (4). **All 617,245 are settled**: one solution is enough for 354,904 of them, two for 259,168, three for 3,172, and one
  position needs four.

**A gap that was found and closed.** The first version of `bad12.cpp` followed `../merge12/s12x.cpp`: one end position of stage 1 per symmetry class,
against one last move from each of the 5 groups of last moves. That leaves out 430 of the 15,056 cases, because the symmetries permute the groups but not
the moves chosen to stand for them. The present `bad12.cpp` goes through all 15,056 cases. As it turned out, none of the 24 cases with bad positions is
among the 430. (The programs here still include `../merge12/s12x.cpp`, but only for its table reader and helper functions; its own main program is not used.)

## 5. Programs

Run from this folder. `T` is a scratch folder outside the repository.

```sh
T="$TMPDIR/btmc"; mkdir -p "$T/work" "$T/s2"
clang++ -O3 -std=c++17 -mcpu=native -o "$T/merged_stage3_btmc" ../merged_stage3_btmc.cpp
clang++ -O3 -std=c++17 -mcpu=native -o "$T/stage2z" ../merge12/stage2z.cpp
for p in check_moves dist33 verify33 bad12 rescue anneal_bad; do clang++ -O3 -std=c++17 -mcpu=native -o "$T/$p" $p.cpp; done
```

| Command | What it does | Time | Memory |
|---|---|---|---|
| `python3 -I compounds.py` | section 1 | 2 s | small |
| `"$T/check_moves" 50 > "$T/moves.txt" && python3 -I compounds.py moves "$T/moves.txt"` | the solver's moves on sticker cubes | 5 s | small |
| `MS3_DIR="$T/work" MS3_KEEP=1 MS3_SAVE=5 nice -n 10 "$T/merged_stage3_btmc"` | section 2; leaves `res13.*` (0.69 GB), the depth-14 states | 29 min | 5.8 GB |
| `S2_SAVE="8 9" S2_DIR="$T/s2" nice -n 10 "$T/stage2z" 2 ext47` | tables of stage 2 | 2 min | 5.7 GB |
| `nice -n 10 "$T/verify33" "$T/work" tail` | repeats the last step of the search literally | 9 s | 1.4 GB |
| `nice -n 10 "$T/verify33" "$T/work" halfturns` | section 3 | 20 s | 1.4 GB |
| `S2_DIR="$T/s2" ./run_bad12.sh "$T/bad12" "$T/bad"` | list of all bad positions, in 50 restartable parts | 27 min | 1.3 GB |
| `MS3_DIR="$T/work" S2_DIR="$T/s2" nice -n 10 "$T/rescue" "$T/bad/bad_all.txt" "$T/cert.txt"` | solutions for case 3 of section 4 | 8 min | 1.8 GB |
| `nice -n 10 "$T/verify33" "$T/work" cert "$T/cert.txt" "$T/bad/bad_all.txt"` | checks every solution for every variant | 21 s | 1.6 GB |
| `"$T/dist33"` | exact distances: self-tests and the 224 old depth-15 states | 31 s | 1.8 GB |
| `nice -n 10 "$T/verify33" "$T/work" pick 1200 1 "$T/pick.txt"` | draws states of the search, with what it says about their distance | 5 s | 1.4 GB |
| `"$T/dist33" check "$T/pick.txt"` | recomputes them (split the file: 500 states take half a minute, 120 at depth 14 a bit over a minute) | 5 min | 1.9 GB |
| `python3 -I check_rescue.py prepare "$T/cert.txt" 60 2024 DIR`, then `"$T/dist33" solve DIR/states.txt DIR/solved.txt`, then `python3 -I check_rescue.py finish DIR` | replays 60 solutions on stickers | 1 min | 1.7 GB |
| `S2_DIR="$T/s2" "$T/anneal_bad" "$T/bad/bad_all.txt" "$T/bad/bad_all.txt" 5` | looks for overlooked bad positions in another way | 5 min | 0.9 GB |
| `BAD12_SEED=1 S2_DIR="$T/s2" "$T/bad12" OUT case 6039` | searches one case again in other random orders | 2 min | 1.3 GB |

The depth-14 states, the list of bad positions and the solutions (0.7 GB) are not in this repository; `DATA.md` lists them under `btmc_depth14/`. With
them the checks `verify33 … tail`, `halfturns` and `cert` run without repeating any search.

`dist33.cpp` and `guard.h` come from a recheck of an earlier bound, with the compounds added and a cap of 3 GB. `dist33` shares only `../up4.h` with the
solver.

## 6. Checks

**The search (D′ = 14)**
- The program's own checks all pass: layer sizes 0-8 from two methods, block method against a literal, slow pull on 920 whole rows, every row
  finished exactly once, layer sizes that add up to the size of the space.
- `verify33 tail`: every state of `res13` has a neighbour outside `res13`, so nothing is deeper than 14.
- `dist33 check`: 1,349 states that the search puts within 13 moves (1,199 random ones and 150 from rows with symmetries) and 181 at depth 14. No
  claim is wrong.
- The 8 examples at depth 14 printed by the search are confirmed by `dist33`.

**The list of bad positions**
- `count_cases.py` (1 s) counts the cases independently, with Burnside's lemma on the sticker model `../halfturn47_review/cube.py`: 15,056, and 6 endings for every
  position. In `bad12.cpp` the orbits of the cases add up to 102 × 12,870 for each wing parity.
- Every part starts with the same tests: the table holds as many start states as the log of `stage2z`; planted pairings are found, each once.
- Every listed pairing is tested again labelling by labelling, and the list of a case is closed under the symmetries that keep the case.
- An earlier scan with another set-up (positions at the end of stage 1 instead of one move before it, so other sets of reached labellings and
  other search trees) had finished 8,691 of the 15,056 cases when it was stopped. All 8,691 lists are identical, with 615,242 bad positions.
- A second search in other random orders (`BAD12_SEED=1`) of the 97 critical cases gives the same 617,245 positions. These are the 24 cases with
  bad positions and all others where less than 10 % of the labellings are reached. Below 4.5 % every case has bad positions, above 19 % none has.
- `anneal_bad` uses nothing of `bad12.cpp`. It looked at 162,577,800 neighbours of listed positions: 6,419 different ones are bad, and all are
  in the list. 197 of 10,989 annealing runs ended at a bad position, always a listed one. The runs cover the 24 cases and the 25 other cases with the
  smallest share of reached labellings.

**The solutions**
- `rescue`: its stage 2 ball has the layer sizes of `stage2z`; on 6,000 random start states it finds 1,015 within 8 moves and 5,304 within 9, exactly
  those of the tables.
- `verify33 cert` plays every solution forwards on the pieces, for all 39,200 variants. It uses no code of `rescue.cpp` and no stage 2 tables. It
  refuses three certificates that were damaged on purpose.
- `check_rescue.py`: 120 random solutions of the complete certificate (two draws of 60), on cubes of 96 stickers. All end at a solvable 3×3×3 with
  paired edges, at most 23 block turns after P (1 + 9 + 13). For 82 earlier solutions of the same positions, `dist33` confirms that they lead to
  depth 14, which is why another one was needed.

## 7. Assumptions left

- Stage 1 needs at most 7 moves; stage 2 with 47 moves needs at most 9 from every stage 1 goal with a suitable legal labelling; the table
  `R_BTM_ext47_8.bin` is right (`bad12.cpp` builds on it). These are checked in `../merge12_review/` and `../btm49_review/` and are not
  repeated here. The table for 9 moves only serves to skip hopeless attempts in `rescue.cpp`.
- The 3×3×3 needs at most 20 face turns (known result).
- `merged_stage3_btmc.cpp`, `bad12.cpp`, `rescue.cpp` and `verify33.cpp` have the same author. The recheck in `../btm49_review/` uses other programs for the
  maximum 14, the list of bad positions and the solutions.
