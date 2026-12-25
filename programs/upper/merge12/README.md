# First programs for stage 2 as a whole

| Program | What it does | Used for |
|---|---|---|
| `stage2z.cpp` | complete breadth-first search of stage 2: all 4,872,348,280,800 pairs of a wing set and a column | Computations 6.1, 6.5 and 8.2; Table 12 in Appendix A |
| `coverz.cpp` | decides which columns are good, that is, whether every pairing of the wings has a legal set within the given distance | Computation 6.5; `../paper_combo/pilot/coverz_desc.cpp` includes it for 6.1 and 8.2 |
| `s2common.h` | the cube, the sets of moves, the numbering of the states | all of these |
| `s12x.cpp` | an older solver for the stages 1 and 2. The programs in `../btm_compound/` include it for its table reader and small functions; it is not a part of the proof | |

The second programs are in `../merge12_review/`, `../btm49_review/`, `../zg8_review/` and `../sstm51_review/`.

| Log | Command | Time, memory |
|---|---|---|
| `logs/m12_s2z_ext47_btm.log` | `S2_SAVE="8 9" stage2z 2 ext47` | 137 s, 5.7 GB |
| `logs/m12_cover_ext47_btm_9.log` | `coverz 2 ext47 prove 9`: all 5,856 classes are good for 9 moves | 100 s, 0.9 GB |
| `logs/m12_cover_ext47_btm_8.log` | the same with 8 moves, stopped at the first bad classes: 9 is attained | 2 s, 0.9 GB |
| `logs/m12_s2z_sstm_all.log` | `S2_ALLFB=1 stage2z 0 ext` | 140 s, 5.7 GB |

`S2_DIR` is the folder for the tables, 0.8 GB for each saved distance (4.9 GB with `S2_ALLFB=1`). To build the programs:

    for p in stage2z coverz; do clang++ -O3 -std=c++17 -mcpu=native -w -o $p $p.cpp; done
