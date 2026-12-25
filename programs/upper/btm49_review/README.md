# Independent review of BTM ≤ 49: stages 1 + 2 + 3 within 29 moves

The second programs for Computations 5.2 and 6.4 to 6.6 of the paper, 24 December 2026. The first ones are in `../btm_compound/`, `../merge12/` and `../merged_stage3_btmc.cpp`,
and "the author" below is their writer. All search and checking code here is new. The first programs were read, not reused; from their files I took only the certificates, the
list of bad positions (to compare) and the depth-14 list (to compare).

## Verdicts

| Point | Verdict | Evidence |
|---|---|---|
| 1. Compounds and case split | **HOLDS** | exactly 33 of the 63 block turns keep the space of stage 3 when a turn of the cube may follow: the 29 and four more. Each of the four equals R L′, R′ L, U D′ or U′ D on all 96 stickers, by one regrip only |
| 2. D′ ≤ 14 | **HOLDS**, given the maximum 15 with 224 states for 29 moves (`../ms3_review/`) | the 224 states found again with my own 29-move search; explicit solutions with 33 moves: 192 need 14, 32 need 13; all replayed on stickers |
| 3. List of bad positions | **HOLDS** | own enumeration of all 15,056 cases with another algorithm: the same 617,245 positions in the same 24 cases, exactly |
| 4. Case (c) certificates | **HOLDS** | all 882,760 solutions replayed; all variants of all 617,245 positions are within 13, looked up in my own depth data |
| 5. Complete replays | **HOLDS** | 2,120 cubes from scramble to a legal 3×3×3; at most 29 block turns |
| **BTM ≤ 29 + 20 = 49** | **HOLDS**, given the assumptions below | |

## 1. Logic

- **The split is exhaustive.** Take the pair of opposite colours with the shortest stage 1. If it needs at most 6 moves: 6 + 9 + 14. If it needs 7, the position P
  after six moves of a shortest solution is at distance exactly 1, so it is one of the 102 (spots, pattern) pairs, and every ending of P costs one move.
  Then either some ending and legal labelling has a stage 2 of at most 8 (7 + 8 + 14), or P is on the list (7 + 9 + 13).
- **The 9 moves need not be shortest.** Only their number counts. (A bad P has nothing shorter anyway.)
- **One representative per class is enough.** The number of legal labellings within 8 moves did not change for 20,000 listed and 20,000 random positions
  under random symmetries and colour exchanges, computed from the definition. The exchanges appear as variants in point 4.
- **The regrip is harmless.** Low and high wings, the U/D, R/L and F/B centres and the 12 patterns stay where they are, and the block turn moves no corner. The replays
  play each compound as block turn + turn of the cube and end at legal 3×3×3 cubes.
- **Stage 1.** One pair of colours alone can need 8 moves (192 of 51,482,970 states). No cube has all three pairs there, so 7 holds for the best pair.

## 2. Merged stage 3

- My search stores rows (matchings up to 16 symmetries) and pulls whole rows, from the goals up. **Layers 0 to 9 with the 29 moves and 0 to 10 with the 33
  moves equal the published numbers**, up to 255,129,104,960.
- The three rows of the old log hold exactly 224 states beyond 14 old moves, so these are all of them.
- **D′ = 14 exactly**: my exhaustive search finds nothing within 13 for 192 of the 224.
- **The depth-14 count was checked by sample only.** On 60,000 random groups (294,000,000 slots) my data and the author's list agree on every slot: 335,627 are at
  depth 14 in both. The sample share is 0.1142 %, the author's total 0.1139 %. The bound does not use this count.
- Sample of the old search: 1.272 % of 7,350,000 slots lie beyond 13 old moves; the complete search says 1.297 %.

## 3. The list of bad positions

- **Endings.** For each P all 63 block turns × 24 turns of the cube are tried, from P itself. Always 64 fit, and 6 are different up to turns that keep the
  F/B axis. Nothing is grouped by kinds of last moves, so the gap described in `../btm_compound/README.md`, section 4, cannot occur.
- **Algorithm.** The top free place gets each possible partner in turn; for the places left, bit sets keep the half-size subsets that stay unreached whatever is
  chosen in the pairs made so far. (The author fixes the set of the smaller wings first.)
- **Stage 2 table.** Built from scratch. All layers equal `../merge12/logs`; 600 random starts agree with a plain two-sided search without symmetry.
- **Tests.** Equal to brute force over all matchings on 1,468 random instances with 4 to 16 places; 100 planted pairings on 24 places found, no others; the hits
  tested again labelling by labelling (all of them in 22 cases, about 2,000 each in the two largest).
- Extra: with 9 moves no pairing is left open in any of the 5,856 classes of starts, so "stage 2 needs at most 9" is confirmed as well.
- SHA-256 of the sorted list: `34295ea59fdffac0180bf560fcde78d2bcb78589b95e36c7a7dbb6e60da84992`.

## 4. The certificates

- For every solution: the last move of stage 1 and the turn of the cube reach a goal of stage 1, the labelling is legal, the nine moves belong to stage 2 and end at
  one of its goals. 1,765,520 coloured cubes (one random variant of each kind per solution) were turned move by move and ended where the short calculation says.
- The 39,200 variants of a position are 2 × 4,900 different ones, because exchanging the names of two pairs of colours is a turn of the cube. All were looked up.
- They lead to 878,127 groups of 4,900 stage 3 states. For each group all slots within 10 + 3 moves were computed.
- **All positions are settled**: 354,904 by one solution, 259,168 by two together, 3,172 by three, one by four.
- 2,000 random bad positions were also solved explicitly within 13 moves (point 5). Eight kinds of spoiled input were tried, and each was refused.

**A mistake of mine, found and fixed.** The first version of the "k more moves" step excluded the wrong axis after a symmetry that swaps x and y. It missed states and
never invented any. The comparison with the author's depth-14 list showed it. The step now reproduces the ball of radius 9 from those of radius 5 to 8, for both move
sets (`logs/s3_nest_*.log`), and everything that used it was run again.

## 5. Complete replays (`replay.py`, Python, own coordinates, 96 stickers)

| Cubes | Stage 1 + 2 + 3 | Longest |
|---|---|---|
| 2,000 at random bad positions, all three pairs of colours need exactly 7 | 7 + 9 + at most 13 | 29 |
| 60 of case (b), all three pairs need 7 | 7 + at most 8 + at most 13 | 28 |
| 60 random cubes | at most 6 + 9 + 13 | 28 |

"Legal 3×3×3" = matching wings, centres in the order of the solved cube, right pieces, twists, flips and equal parities. Seven kinds of broken cubes are refused, 150 each.

## What rests on other work

- The old merged stage 3 search: maximum 15 with exactly 224 states at 15 (recomputed in `../ms3_review/`; here only layers 0 to 9, the 224 states and a sample).
- The 3×3×3 needs at most 20 face turns.
- All C++ programs here share `geo.h`. It is built from integer coordinates, equals `../up4.h` entry by entry, and the Python replays do not use it.

## Running it

`./rerun.sh WORKDIR` repeats everything (about 35 minutes, 10 GB of disk, at most 6.5 GB of memory); `./rerun.sh WORKDIR step ...` runs single steps.
`./rerun.sh WORKDIR quick` replays the saved solutions in `data/` in a second. The head of the script lists times and which steps are heavy.
Delete WORKDIR afterwards.
