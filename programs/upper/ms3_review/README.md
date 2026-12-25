# Independent recomputation of the merged stage 3 depth

Question: how many moves does stage 3 ("merged stage 3" in the programs) need at worst, in SSTM, OBTM and BTM (Computation 5.1 of the paper)?
The claims come from one run each of `../merged_stage3.cpp` by "the author". This folder recomputes them with separate code.

## Results

| Metric | Claim | Verdict | My maximum | States there | Layer counts | Log |
|---|---|---|---|---|---|---|
| SSTM | 15 | HOLDS | 15 | 36,245,666,616 | all 16 equal the author's | `logs/sstm_run.log` |
| OBTM | 16 | HOLDS | 16 | 7,637,655,984 | all 17 equal the author's | `logs/obtm_run.log` |
| BTM, 29 moves | 15 | HOLDS | 15 | 224 | all 16 equal the author's | `logs/btm_run.log` |
| BTM, 33 moves | 14 | HOLDS (the maximum only) | 14 | not recounted | 0 to 8 equal; 9 to 14 not recomputed | see "33 moves" |

Layers as recomputed (equal to `../full_run_sstm.log`, `../full_run_obtm_D16.log` and `../full_run_D15.log`, see `claims.py`):

| Depth | SSTM | OBTM | BTM, 29 moves |
|---|---|---|---|
| 0 | 4 | 4 | 4 |
| 1 | 12 | 12 | 12 |
| 2 | 160 | 136 | 196 |
| 3 | 1,676 | 1,424 | 2,400 |
| 4 | 18,660 | 14,272 | 31,256 |
| 5 | 211,448 | 136,892 | 411,236 |
| 6 | 2,382,216 | 1,325,780 | 5,394,424 |
| 7 | 27,315,600 | 13,117,156 | 71,473,680 |
| 8 | 314,794,288 | 131,479,736 | 937,808,584 |
| 9 | 3,560,966,264 | 1,291,173,056 | 11,898,095,880 |
| 10 | 38,598,242,136 | 12,284,661,076 | 143,836,041,800 |
| 11 | 388,883,168,976 | 112,703,487,376 | 1,520,540,889,888 |
| 12 | 3,186,856,984,936 | 920,140,388,844 | 10,286,905,051,488 |
| 13 | 14,331,348,956,376 | 5,527,990,171,852 | 15,835,737,719,904 |
| 14 | 10,179,455,370,632 | 15,510,364,614,384 | 365,361,159,024 |
| 15 | 36,245,666,616 | 6,072,735,852,016 | 224 |
| 16 |  | 7,637,655,984 |  |

### 33 moves

The set with R L', R' L, U D' and U' D at cost 1 was not searched in full. Its maximum follows from the BTM run and a light check:

- At most 14: every state except the 224 deepest ones is within 14 of the 29 moves already. For one state of each of their 5 classes a solution
  of at most 14 of the 33 moves was found (`logs/sticker_btm33_224_within14.log`).
- At least 14: for 4 of the 5 classes (192 states) a complete search finds no solution of 13 moves. The fifth (32 states) needs 13
  (`logs/sticker_btm33_224_complete13.log`). This is the split 192 + 32 that `../btm_compound/README.md` gives.

Not recomputed: the number of states at 14 (claimed 32,090,243,456) and layers 9 to 13. Layers 0 to 8 agree (`logs/test_cover_btm33.log`).
The full search that gives them was not run (1.5 to 2 hours, estimate).

### Single states

Checks of single states on the 96-sticker cube, by complete search (`logs/sticker_*.log`):

| Metric | Random states with the distance the search gave | Deepest states: a complete search one move below the maximum finds no solution |
|---|---|---|
| SSTM | 60 of 60 | 18 of 18: 12 sampled from the deepest set, 6 random states that the search puts beyond 14. Three of the 12 were searched further and have a solution of exactly 15 |
| OBTM | 60 of 60 | 20 of 20, sampled from the deepest set. One of them was searched further and has a solution of exactly 16 |
| BTM, 29 moves | 60 of 60 | 5 of 5, one state of each class. All five have a solution of exactly 15 |

The states are in `logs/states`. `sticker_checks.sh` has the exact command of every check and compares a repeated check with its log.

The 224 deepest BTM states form 5 classes of 64 + 64 + 32 + 32 + 32 states (`orbits.cpp`, `logs/btm_deepest_orbits.log`); they are listed in
`logs/btm_deepest_all.txt`. No other state needs 15 moves, because the run is complete.

| Run | Computing time | Peak memory | Peak disk |
|---|---|---|---|
| SSTM | 1.5 h | 4.70 GB | about 2 GB |
| OBTM | about 1.5 h awake (interrupted once, machine asleep twice) | 6.77 GB | about 3 GB |
| BTM, 29 moves | 58 min | 6.64 GB | about 8 GB |

### Which source made which result

`search.cpp` changed between the runs, the four headers did not. Built again, the three sources gave the binaries that ran, bit by bit (Apple clang
21.0.0, Apple M4). In this copy only the lines that choose the data folder are changed: it is now taken from the environment variable `CUBE_DATA`.

| Run | Source | Difference |
|---|---|---|
| SSTM | `search_sstm_run.cpp` | `mode=axes` only, first storage format |
| OBTM | `search_obtm_run.cpp` | `mode=cover` added, short storage format, only layer A is pushed |
| BTM | `search.cpp` | in `mode=axes` the F/B blocks run as soon as they can, to save disk |

`search_sstm_run.cpp` had been overwritten and was restored from the recorded edits; the comparison above covers it.
The OBTM run was interrupted once and went on from its journal.
The lists of finished runs were deleted to free the disk. Their journals and samples are in `logs/`; a rerun starts from the beginning.

## The problem, as taken from `stages.cpp` and the header of `merged_stage3.cpp`

- State = (pi, c). pi is the matching of the 12 "low" wing places to the 12 "high" ones (even, 12!/2 of them). c = centre colours
  (70 x 70 x 12) and one parity bit, 117,600 in all. 28,165,294,080,000 states.
- Goals: pi = identity and the solved centres in the four frames {1, x2, y2, z2}, parity 0.
- Moves H2 (29): half turns of every block of 1 or 2 adjacent layers, quarter turns of the single outer layers L, R, D, U.
- Costs: SSTM = layers turned, OBTM = 1 with an outer layer and 2 without, BTM = 1. Only the cost-1 moves are searched. The
  cost-2 moves add nothing: `plain.cpp` gets the same layers with all 29 weighted moves and with the cost-1 moves only.

## Method (`search.cpp`)

1. Rows are centre configurations: 2,520 classes under the 64 symmetries. A row is a bitmap over all 239,500,800 matchings.
   Together the rows of the 2,520 classes stand for every state (sum of the orbit sizes x 12!/2 = all states; checked).
2. Breadth-first search gives S_A, all states within A moves, exactly. It stays in memory.
3. The next levels are unions of whole sets, `S_(d+1)(x) = S_d(x) u all m^-1 S_d(m x)`, up to S_(L-1), with L = A + 3 or A + 4.
4. U_L = the states farther than L. A solution of L moves starts with a move on one of three axes, so a state is in U_L if it is
   missed by the three unions "first move on U/D", "on R/L", "on F/B".
   - `mode=axes` makes all three unions. The R/L one is the U/D one of a rotated row.
   - `mode=cover` makes the U/D union for a cheap set of rows that gives every class at least one of its two tests. Every state
     that is left over is then tested one by one: it is in U_L if no word of at most two moves takes it into S_(L-2).
5. `U_(d+1)` = the states of U_d with every neighbour in U_d. The first empty set gives the maximum.

Nothing is sampled and nothing is a bound, so the layer sizes are exact and must add up to the number of states (checked).

Shared with the author's program: the identities in steps 4 (`mode=axes`) and 5, and the choice of A and L.
Different: the geometry (own 3D coordinates; `up4.h` is not used), rows and columns exchanged (the author stores canonical
matchings x centre columns), the index of the matchings, the symmetry handling, the push lists, storage, file formats, all code, and
the last step of `mode=cover`.

## What is still assumed

- The states, goals, moves and costs are the ones described above, as read from the author's files. Whether every position that the staged
  solver can hand to stage 3 is one of these states is not checked here.
- The program, the compiler and the hardware are correct. Each metric had one full run. Inside a run the counts of a class were computed
  from different blocks and had to agree (2,520 classes; 7,416 evaluations in SSTM and BTM, 3,094 in OBTM).
- The 33-move maximum also uses that the 64 symmetries permute the 33 moves (checked by `model.h`).

## Files

| File | Purpose |
|---|---|
| `model.h` | the problem from 3D coordinates, with built-in checks |
| `sticker.h` | a second, separate model: 96 real stickers |
| `check_model.cpp` | every move, cost, goal, symmetry and recolouring of `model.h` against the sticker cube |
| `index.h`, `test_index.cpp` | index of the matchings; checked on all 239,500,800 addresses |
| `engine.h`, `test_engine.cpp` | threads, memory guard, row operations, coded lists; compared with slow versions |
| `blocks.h`, `plan.cpp` | classes, axis blocks, push lists; `plan` prints sizes only |
| `search.cpp` (and the two `search_*_run.cpp`) | the search. Journal and lists go to `$CUBE_DATA/ms3_review/<metric>`; the same command resumes |
| `plain.cpp` | sticker-cube search without symmetry: shallow layers, and complete distance proofs for single states |
| `orbits.cpp` | how many states the listed deepest states stand for under the 64 symmetries |
| `describe.cpp` | writes states of the search as physical cubes for `plain.cpp` |
| `claims.py` | compares a finished log with the author's layer counts, depth by depth |
| `sticker_checks.sh` | the commands of all sticker checks; repeats them and compares with the logs |
| `waitslot.sh`, `run_metric.sh` | wait until enough memory is free, then start one search under `nice` and append to its log |

Tests of the whole program on small cases (`logs/test_*.log`): A = 4 or 5, L = 8, a few classes, compared with the plain layers up to
depth 8. They cover all three metrics, the 33-move set, both modes, both storage formats, and two interrupted runs that end with the same files as
the uninterrupted ones: one stopped four times (`mode=axes`), one stopped once and killed once in a left-over step (`mode=cover`, 33 moves).

## Rerun

```
B=$(mktemp -d)
for p in check_model test_index test_engine search search_sstm_run search_obtm_run plain describe orbits; do clang++ -O3 -std=c++17 -mcpu=native -o $B/$p $p.cpp; done
$B/check_model; $B/test_index; $B/test_engine                   # logs/check_model.log and so on
$B/plain bfs 0 7; $B/plain bfs 1 8; $B/plain bfs 2 7            # layers without symmetry
./sticker_checks.sh $B/plain sstm_deep                          # one of the checks; without a name it lists them
```

The searches, with the commands of the runs (`logs/*_run.log`), under `nice -n 5`. They need the environment variable `CUBE_DATA` (see `DATA.md`):

```
$B/search_sstm_run 0 10 14                      # SSTM; the first 12 blocks came from a trial with stop=12, and this command went on from there
$B/search_obtm_run 1 11 15 reserve=4            # OBTM; the same command again after the interruption
$B/search 2 10 13 mode=axes reserve=3           # BTM, 29 moves
$B/search 2 9 13 comp=1 elim=4                  # BTM, 33 moves: not run
python3 claims.py <log> sstm|obtm|btm|btm33
```

The log of the SSTM trial was not kept; its 12 blocks are in the journal (`logs/sstm_journal.txt.gz`).
The present `search.cpp` can do all of them: `search 0 10 14 mode=axes` for SSTM, `search 1 11 15` for OBTM.
A run writes to `$CUBE_DATA/ms3_review/<metric>` and goes on from the journal it finds there, so empty that folder for a fresh run.
Exit code 2 = too little disk left, 3 = memory cap (6.8 GB) reached. In both cases the same command goes on from the last finished block.
