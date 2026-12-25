# Recheck of stages 1 and 2: the parts that the paper uses

This folder is a part of a larger recheck of earlier bounds for the stages 1 and 2. The paper uses three of its computations. All search code here
is new; the first programs (`../stages.cpp`, `../merge12/`) were read, not reused. `../btm49_review/` contains a further recheck of Computation 6.5.

| Paper | What is computed | Program | Log |
|---|---|---|---|
| Computation 6.4 | stage 1 in BTM: for every arrangement of the centres one of the three pairs of colours is within 7 moves of an end of stage 1 | `s1rule.cpp` | `s1_btm_p12.log` |
| Computation 6.5 | stage 2 in BTM with 47 moves: every column is good for 9 moves | `layers.cpp`, `labels.cpp` | `layers_btm47.log`, `labels_btm47_p12_9.log` |
| Appendix A, Table 12 | the numbers of pairs at each distance in BTM (47 moves) and in SSTM (43 moves) | `layers.cpp` | `layers_btm47.log`, `layers_sstm43.log` |

The 47 moves are the 43 turns that keep the special pair on its two faces, and the four compounds R L', R' L, U D' and U' D. `geo.py` checks on all
96 stickers that each compound equals one turn of the two inner layers followed by a rotation of the whole cube. So a compound is one BTM move
(Lemma 2.2 of the paper).

## Results

- **Stage 1.** One pair of colours has 51,482,970 states (its places, and how the two colours share them). A fixed pair needs at most 8 moves, and
  192 states need 8. The program then goes through all 1,577,585,295 ways to divide the 24 centre places among three pairs. The best of the three
  pairs never needs more than 7 moves.
- **Stage 2.** The 77,220 columns fall into 5,856 classes, and all of them are covered at 9 moves: no pairing of the wings has all its 2,048 legal
  sets beyond 9. The lowest share of wing sets within 9 moves is 17.961%. With 8 moves this fails: a run that was stopped after 20 classes found 7
  bad ones.
- **Layers.** The searches reach all 4,872,348,280,800 pairs of a wing set and a column. The largest distance is 12 in BTM and 13 in SSTM.

## Checks of the programs

| Check | Result |
|---|---|
| Sizes of all layers against the first program (`../merge12/logs/m12_s2z_ext47_btm.log`, `../merge12/logs/m12_s2z_sstm_all.log`) | equal |
| Distances 0 to 5 against a search without symmetry that uses physical turns only (`pos.cpp`, `first_layers.log`) | equal |
| States beyond 9 moves, added up over the columns of the pairing test | 98,767,039,112, as in the search |
| Pairing test against brute force over all pairings, 8 to 12 places (`labels_selftest.log`) | 6,300 random tables, always equal |
| Random pairings planted in the tables: 48 in the self-test, and one in each of 255 classes of the real table (`labels_plant_btm47_9.log`) | all found |

All programs here share one description of the cube, `geo.h`. `geo.py` writes it from integer rotation matrices and checks that it equals
`../up4.h` entry by entry.

## Running it

`./rerun.sh WORKDIR` runs everything, `./rerun.sh WORKDIR step ...` single steps. It needs about 12 GB of free disk space; delete WORKDIR afterwards.
The script is a shortened version of the one that ran. In the run of the log the search for SSTM also wrote files that other parts of the larger
recheck needed (the lines "wrote" in the log).

| Step | Programs | Time (Apple M4, next to other jobs) |
|---|---|---|
| build, s1, plain | `geo.py`, `s1rule.cpp`, `pos.cpp`, `layers.cpp` | about 1 min |
| bfs-sstm, bfs-btm | `layers.cpp` | 157 s, 260 s |
| labels | `labels.cpp` | 123 s, 5 s, 289 s |

Every program uses less than 2 GB of memory. The searches also map layer files of 5 GB each.
