# Review: stages 1 + 2 ≤ 16 in SSTM, so SSTM ≤ 16 + 15 + 20 = 51

The second programs for Computations 8.1 to 8.6 of the paper, 24 December 2026. The first ones are in [`paper_combo/pilot/`](../paper_combo/pilot/README.md); "the authors" are their writers.

## Verdict: HOLDS

Every position of the 4×4×4 reaches a start of merged stage 3 within 16 slice turns. I found no error in the claim, and all of the authors' numbers
that I compared are right.

With the shorter list of routes described next, I recomputed every step up to there with new programs, in full rather than on samples. The authors' own
list also uses the stage 2 bounds behind zg10 (10 moves) and zeta (11 moves), which come from "the SSTM 52 review", the recheck of an earlier bound SSTM ≤ 52
(`../sstm52_review/` has the parts of it that are still used). The total of 51 uses two more facts that are not part of this check:

- merged stage 3 needs at most 15 slice turns (recomputed in [`../ms3_review/`](../ms3_review/README.md)); I checked that its set
  of starts is exactly the set in which stages 1+2 end;
- the 3×3×3 needs at most 20 face turns (cited).

**The proof can be shortened.** Two of the five routes are enough: p12 ≤ 9 and zg9 ≤ 7. They leave 16,021 classes instead of 15,965. I made
certificates for the 56 extra classes ([`extra56_words.txt`](extra56_words.txt)). Then the depth-10 columns (zg10), the 11-move bound
(zeta) and the old stage 1 ("ours") are not needed at all. The paper uses this shorter proof.

## Facts checked

"From the authors" is what a check takes from them; everything else is computed by my own programs. Logs are in `logs/`, without the ending `.log`.

| # | Fact | Verdict | How it was checked | Result | From the authors | Log |
|---|---|---|---|---|---|---|
| 1 | **Depth-9 good columns (Z9)**: for 7,686 column classes, every pairing of the wings has a legal set within 9 moves | HOLDS | reach sets from the definition (all states within 5 moves of a goal, all words of ≤ 4 moves), then a complete search for a bad pairing in every class | **7,686 good, 0 bad, 0 undecided**; 1.63 × 10¹¹ nodes, 3.8 thread-hours | the list of classes, as a claim | `z9_read`, `z9_prove` |
| 2 | Family lemma: 7 moves are enough from every p12 goal | HOLDS | all 72 start configurations, and two controls that must fail | 72 of 72 good; with 6 moves 0 of 72, with odd wing parity 0 of 72 | nothing | `lemma` |
| 3 | **zg9 stage 1′ table**, and those of p12, zeta and zg10 | HOLDS | all four rebuilt, layer by layer, until every state was reached | every layer equals the authors' count; each table sums to 1,325,171,647,800 states | the depth-10 list, only for zg10 | `layers_*`, `compare` |
| 4 | The same distances without any table | HOLDS | plain breadth-first ball around the goals, then all words from the other side | equal for 3,000 random states (zg9) and 4,000 (p12); raw layers 0–2 of zg9 and 0–5 of p12 equal | nothing | `rawcheck_z9`, `rawcheck_p12` |
| 5 | **Exact uncovered set** at T = 16 | HOLDS | full scan of all classes with the routes p12, zeta, zg10, zg9 and switching between the three pairs ("ours" is part of zeta) | **15,965 classes, 3,046,080 raw states**: 10,803 at p12 distance 10 and 5,162 at 11; pair A alone 16,010,949. All equal to the authors' numbers | nothing beyond the two lists | `cover_full`, `dist_p12`, `cover_p12` |
| 6 | Arithmetic of the routes | HOLDS | p12 9+7, zg9 7+9, zg10 6+10, zeta 5+11, certificates \|w\| + (16 − \|w\|) | all 16; then 16 + 15 + 20 = 51 | the 10 and the 11 come from the SSTM 52 review | – |
| 7 | **All certificates** | HOLDS | own checker: decodes the class, plays every word, joins the family sets, complete search | **15,965 of 15,965 hold**, none undecided; 963,754 words (570,794 of 10 moves, 392,960 of 11); the smallest union has 428,182 wing sets | class numbers and words | `cert_check` |
| 8 | Certified classes = uncovered classes | HOLDS | canonical forms under the 48 symmetries and both exchanges of names | 0 uncovered classes without a certificate, 0 certificates outside the list | – | `cert_match_full` |
| 9 | Only the routes p12 ≤ 9 and zg9 ≤ 7 | NEW | scan; own certificates for the rest, written to a file and checked again from the file | 16,021 classes left; the 56 new ones all certified (8,680 words); 0 without a certificate | as in 1 and 7 | `cover_min`, `cert_make`, `cert_own`, `cert_match_min` |
| 10 | Hand-off to merged stage 3 | HOLDS | starts compared with `../ms3_review/model.h` | same places, 12 patterns, 20 moves, 117,600 configurations and parity rule | nothing | `geotest` |
| 11 | **Replays** of real positions | HOLDS | solved along the routes by my programs, replayed by a separate sticker model in Python | **516 of 516 solved**, at most 50 moves; 516 of 516 spoiled solutions are rejected | the words of the certificates | `solve`, `replay` |

Positions of the replays (every one within 16 + 15 + 20):

| Positions | Count | Longest 1+2 | Longest stage 3 | Longest 3×3×3 | Longest total |
|---|---|---|---|---|---|
| random, route p12 | 154 | 15 | 14 | 20 | 48 |
| random, route zg9 | 46 | 15 | 14 | 20 | 49 |
| p12 fails for all three pairs, and the best pair needs exactly 7 moves to Z9; hard wings | 60 | 16 | 14 | 20 | 50 |
| certified classes, half of them with the smallest unions; hard wings | 200 | 16 | 14 | 20 | 50 |
| the 56 classes with my own certificates; hard wings | 56 | 16 | 14 | 20 | 50 |

"Hard wings" are pairings found by a local search to have few legal sets in reach, down to 2 of 2,048.

## What the argument is

A position is given by its centre colours, the pairing of its 24 wings and the wing parity p. One move turns one layer, so there are 36 moves.

1. A **class** fixes the spots of a pair P, of P's first colour and of a second pair, and p. There are 6,902,491,710 classes.
2. A **route** brings P onto an axis into a set of good start columns (stage 1′), and then finishes stage 2 within a fixed number of moves.
   "Good" means: whatever the pairing of the wings is, one of its 2,048 legal ways to call the wings low and high is solved in time.
3. P may be any of the three pairs. A class does not fix the colours inside the other two pairs b and c, so switching counts only if all
   35 splits of b (or all 35 of c) are covered.
4. What no route covers gets a **certificate**: words that end at p12 goals. The sets solved after a word w within 16 − |w| moves are pulled
   back through w. If their union has a legal set for every pairing, all positions of the class are solved within 16.

**Logic points checked**
- A legal set stays legal under moves: both sides of "sign = p" change by the parity of the move (19,200 tests, and the argument at the head of `cert.cpp`).
- All 48 symmetries are even on the wing places. All goal sets are unions of whole symmetry classes; the programs stop if one is not.
- Neither a route nor a certificate looks at the colours inside b and c.
- Ending on HIGH instead of LOW exchanges all 12 names, which is an even number.
- The certificate words are not trusted. Each is played, and must end at a start of merged stage 3 with p = 0.

## How the search for bad pairings was tested

Facts 1, 2, 7 and 9 all rest on one search (`pairs.h`), so it got the most tests.

- **Brute force.** It agrees with a check of all pairings on 44,120 random families with 8, 12 or 16 places, both good and bad ones.
- **Planted cases, 24 places.** 60 of 60 planted bad pairings are found. After one legal pair of sets is made reachable, 60 of 60 are reported good.
- **It does say "bad".** On the 226 classes the authors tested but did not claim, it finds a bad pairing in 220, each confirmed from the definition.
  That is exactly the authors' number.
- **Attack.** A local search looks for pairings with few legal sets, without using the complete search. It finds a bad pairing in 100 of the 220
  bad classes, and none in 1,000 claimed classes. The margin is small: in at least five classes some pairing has only 2 of its 2,048 legal sets
  within 9 moves. So I attacked the 40 tightest classes again with 60,000 searches; 2 stayed the minimum.
- **Second implementation.** The search of the SSTM 52 review (`../sstm52_review/pairing.h`, unchanged) decided my reach sets for these 40
  classes and for 30 bad ones: 70 of 70 verdicts agree.

## Independence

- All programs here are new, and none of the authors' programs was run. Three things of theirs are used: the list of depth-9 columns and the words of the
  certificates, as claims that are then proved, and the list of depth-10 columns, only to compare facts 3 and 5. Their printed counts serve for
  comparison, and `geotest` compiles their header `up4.h` to match the two numberings.
- I had read the authors' code and the code of the SSTM 52 review before. My search uses the same idea as theirs (two families, even and odd,
  and the same counting argument for dropping a node). A mistake in the idea would therefore be shared; the brute-force tests are there to rule
  that out. The implementation differs: it stores half of each family and tests part of a node first.
- `pairing.h` of the SSTM 52 review is reused only in the last test above.
- My stage 1′ table is organised like the earlier ones (orbit of P's spots × splits). Fact 4 checks it without tables, classes or symmetries.
- The long run of fact 1 used a version of `pairs.h` without the early test. The final version passes the same tests and gives the same verdict on
  every tenth of the 7,686 classes (769, `z9_tenth`). It also made the verdicts on the 226 other classes and on all certificates.

## How to read two of the authors' logs

1. `coverz_desc_sstm_9.log`: the shares of the tested classes go from 99.90% down to **15.98%**, and the weakest class that is claimed good has 15.99%.
   The 16.07% in the log is only its last progress line.
2. `scan2_SSTM16.log`, line "uncovered without route 1" (15,991 classes, 3,051,072 raw): this counts only the candidates of that program, the classes with p12
   distance > 9. Without the route p12, **16,057** classes (3,063,744 raw) are left; the other 66 are those that only p12 covers.

The 6 classes that the authors left undecided at depth 9 are all good. The route "ours" is part of zeta (known from the SSTM 52 review), so it can never
add anything.

## Limits

- Merged stage 3 ≤ 15 and the 3×3×3 bound of 20 were not recomputed here. A side result supports the first: the exact distances of 20,000 random starts,
  by my own solver, fit the layer sizes of `../ms3_review/` (chi-square 3.2 and 3.0 with 5 degrees of freedom); 21 are at 15, none beyond.
- The 22,560 column classes that the authors did not test at depth 9 were not tested here either. The proof does not use them.
- The facts behind zg10 (columns good at depth 10) and zeta (11 moves) come from the SSTM 52 review. The shorter list of routes does not need them.
- As with every computation: the compiler, the hardware, and that my programs do what they say.

## Files and rerun

    cd programs/upper/sstm51_review
    ./run_all.sh                        # everything from the sources, about 1.5 hours with 8 threads (estimate); needs files of the first programs, see DATA.md
    python3 replay.py solutions.txt     # only the sticker replay, under a second

I ran the steps one by one with the commands in `run_all.sh`, not the script in one go. The largest program needs 3.9 GB; each one ends itself above
its own memory cap. (Two runs of the solver did, and were repeated with less memory or a higher cap.) Data are in
`$CUBE_DATA/sstm51_review/`, checksums in `logs/checksums.txt`.

| File | Purpose |
|---|---|
| `geo.h`, `geotest.cpp` | geometry from 96 stickers; comparison with `../up4.h` and `../ms3_review/model.h` |
| `pairs.h`, `pairs_test.cpp` | the search for bad pairings; brute-force and planted tests |
| `cols.h`, `zcol.cpp` | stage 2 columns, reach sets, proof of the depth-9 classes |
| `climb.h`, `attack.cpp` | local search that tries to refute them |
| `cross.cpp`, `cross_compare.py` | the hardest cases decided by the search of the SSTM 52 review |
| `st1.h`, `scan.cpp`, `run_scans.sh`, `compare.py` | stage 1′ tables, uncovered classes, comparison with the authors' numbers |
| `raw.h`, `rawcheck.cpp` | the same distances without tables |
| `fam.h`, `certs.h`, `cert.cpp`, `run_certs.sh` | family lemma, checker for the certificates, own certificates |
| `extra56_words.txt` | certificates for the 56 classes that only the dropped routes covered |
| `pos.h`, `stage3.h`, `cube3.h`, `solvetest.cpp`, `solve.cpp`, `run_replays.sh` | complete solutions of real positions |
| `replay.py`, `solutions.txt` | their replay on a sticker model of its own; the 516 solutions |
