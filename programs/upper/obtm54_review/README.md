# Independent review of "stages 1 + 2 take at most 18 OBTM moves" (24 December 2026)

The second programs for Computations 7.1 to 7.3 of the paper; the first ones are in [../paper_combo/](../paper_combo/README.md), and "the author" below is their writer.
Together with stage 3 and the 3×3×3 the result gives OBTM ≤ 18 + 16 + 20 = 54.
Own code throughout: own geometry, own table with a different index, own families, a different matching search, own certificates, own
solvers and an own sticker model. The author's saved lists are only compared with. Computed, not proven in Lean.

## Verdict

| Part | Verdict |
|---|---|
| Stage 1′ table (parity-aware, diameter 12) | **HOLDS** |
| B₇ = ∅ for even wing parity | **HOLDS** (false for odd parity) |
| Route switch (settles all but 764 classes at distance 12) | **HOLDS**, given that the 43-move stage 2 takes at most 11; not needed (below) |
| 764 row certificates | **HOLDS** |
| Hand-off to merged stage 3 | **HOLDS** |
| Stages 1 + 2 ≤ 18 | **HOLDS** |

**A shorter proof.** My own certificates cover all 17,470 classes at distance 12, not only the 764. So every position is solved by
11 + 7 or 12 + 6. The route switch, T1 (the distances of stage 1 alone) and the 43-move stage 2 can be dropped from the argument. The paper
uses this shorter proof, and the first programs have since made certificates for all 17,470 classes, too (`../paper_combo/README.md`).

## The argument, as checked

Class of a position: x = (a, a1, b, p) = spots of pair A, of one of its colours, of a second pair, and the wing parity.
d(x) = distance to: pair A on an axis with its pattern in P12, second pair on another axis, wing parity even.

1. **d(x) ≤ 11.** Go to the target. There, for each of the 24 even columns and every matching of the wings, one of the 2,048 legal
   labellings is within 7 moves of a stage 3 start (B₇ = ∅). Total ≤ 18.
2. **d(x) = 12.** For each of the 17,470 classes there are words of 12 moves to targets such that fewer than 2,048 wing sets are not within
   6 moves of a stage 3 start after any of them. Every matching has 2,048 different legal labellings, so one of them is covered. Total ≤ 18.

Facts used, each checked by a program:

- A labelling S is legal iff parity(M, S) = wing parity, that is, iff an even number of edges is relabelled. Exactly 2,048 of 4,096 are. Moves and
  symmetries keep legality, because all 48 symmetries are even on the 24 wing places (`symcheck`).
- Target and entry set are closed under the 48 symmetries, both colour exchanges and relabelling all 12 edges. So one certificate serves
  its whole class (`symcheck`).
- Every block turn is one or two of the 36 unit moves, by its OBTM cost, and a rotation. So distances in unit moves are OBTM distances (`geomcheck`).
- Every entry state is turned by a rotation into the merged stage 3 start conditions (`symcheck`; read off the stickers in `replay.py`).

**The parity matters.** For odd wing parity all 24 columns have matchings with no legal labelling within 7 (`b7_odd7_control.log`).
The target of stage 1′ therefore includes even parity. The class counts at d = 11 and d = 12 (860,329,718 and 17,470) agree with the published ones
(Section 10.4 of the paper).

**Route switch.** A split of another pair counts as covered if T1 ≤ 7 or its own stage 1′ distance is ≤ 11, and all 35 splits must be
covered. So the rule can be read off the position. With T1 ≤ 7 as the only alternative, 7,494 classes would stay open instead of 764.

## Numbers

| | own result | author |
|---|---|---|
| raw states / classes | 1,325,171,647,800 / 6,902,491,710 (also by Burnside) | same |
| classes at d = 9 / 10 / 11 | 1,242,871,835 / 4,670,577,531 / 860,329,718 | same |
| classes at d = 12 | 17,470 (raw 3,340,416) | same set of classes |
| switch: pair A / another pair / left | 9,576 / 7,130 / 764 (raw 146,688) | same set of 764 |
| author's certificates | 764 of 764 valid, 223,259 words, largest residual 2,046 | same residuals |
| own certificates | 17,470 of 17,470; words per class mean 270, max 467; largest residual 2,046 | – |
| F₆ and F₇ of an even column | 86,172 and 410,924 (4 columns), 81,028 and 484,688 (8), 87,584 and 565,082 (8), 159,092 and 880,932 (4) | same |
| F₇ common to all 24 even columns | 312,700 sets = 156,350 cuts (155,174 are published for a stage 2 in which the special pair never leaves its faces, see Section 10.4 of the paper) | same |
| bad matchings at depth 7, even | 0 in each of the 6 different columns, 0 for the common family of all 24; complete searches | same |
| bad matchings at depth 6, even (control) | found in all 6 columns, recounted directly; so 7 is attained | |

## Checks of my own programs

- Geometry equals `../up4.h` (63 moves, costs, symmetries, LOW/HIGH, P12).
- Table: 200,000 random raw states walked to a raw target, lengths distributed like the layers. Table look-up and table build use different code.
- Matching search: 2,520 small cases against brute force, 12 planted matchings at full size found, and gone after removing one labelling.
- Families: 400 members reached a stage 3 start with exactly the tabulated number of moves; 400 non-members have no word of at most 7.
- Stage 3 solver: ball sizes 4, 12, 136, 1424, 14272, 136892, 1325780, 13117156 equal those of `../merged_stage3.cpp`.
- 3×3×3 legality test: accepts scrambles by outer turns; rejects an edge flip, an exchange and a corner twist.

## Replays (own sticker model, 96 stickers)

Full solutions: 66 positions, all ending in a legal 3×3×3 with stages 1 + 2 ≤ 17 and stage 3 ≤ 15.

- 12 random or scrambled positions;
- 32 positions in distance-12 classes, moved by random symmetries including mirrors: 14 by the certificate route, 18 by the author's rule;
- 16 with pair B or C as the special pair, both routes;
- 6 of the matchings that are bad at depth 6: each took exactly 7 in stage 2′.

Stages 1 + 2 only, with every stage 3 start condition read off the stickers: 870 positions, all correct.

| Sample | Positions | Largest stages 1 + 2 |
|---|---|---|
| random | 250 | 17 |
| distance-12 classes, certificate route | 500 | 18 (12 + 6) |
| distance-12 classes, author's rule (pairs A, B and C used) | 120 | 17 |

## Rerun

```
zsh run_all.sh            # everything, about 20 minutes on 6 free threads
QUICK=1 zsh run_all.sh    # all steps, samples of the long ones, about 5 minutes
```

The quick mode was run once from an empty folder: all steps passed, and the table, the depth-12 list and the families came out bit for
bit the same. The last step (the 870 positions) was added afterwards and tested on its own. The full mode was not run as one script; its
steps were run one by one with the same commands.

Largest job: the table, 1.83 GB, 216 s. Own certificates: 4 parts of about 4 minutes on 2 threads each. B₇: 2 to 9 minutes per column on one
thread, common family 15 minutes (machine shared with other jobs).

| File | Content |
|---|---|
| `geom.h`, `geomcheck.cpp`, `symcheck.cpp` | geometry from integer coordinates; comparison with `up4.h`; symmetry and legality facts |
| `s1p.h`, `s1p.cpp`, `burnside.py` | stage 1′ table over (a, a1) classes; class count |
| `fam.h`, `match.h`, `b7.cpp`, `members.cpp` | distance families, complete matching search, tests |
| `classes.cpp`, `cert.cpp` | depth-12 classes and route switch; certificates |
| `route.cpp`, `st3.cpp`, `replay.py` | solvers for the replays; sticker model and all checks of the replays |

## Assumptions not removed

- Merged stage 3 takes at most 16 from every start (recomputed in [../ms3_review/](../ms3_review/README.md), not here), and the 3×3×3 at most 20.
- For the route switch only, which the paper does not use: the 43-move stage 2 takes at most 11.
- The table uses the 192-fold symmetry; the walks, the Burnside count and the agreement with the author's table support it.
- Compiler and hardware.
