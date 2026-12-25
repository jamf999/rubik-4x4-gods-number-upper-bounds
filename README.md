# Staged upper bounds for God's number of the 4×4×4 Rubik's Cube

God's number of a puzzle is the least number of moves that is enough to solve every position. This repository contains a paper, a formal proof in Lean 4,
and the programs behind them. Together they give three upper bounds for the 4×4×4 cube:

| Metric | What one move may turn | Bound | Moves in the stages | Lean theorem |
|---|---|---|---|---|
| BTM | any block of layers | **49** | 7 + 8 + 14 + 20 | `btm_le_49` |
| SSTM | one single layer | **51** | 16 + 15 + 20 | `sstm_le_51` |
| OBTM | a block that contains an outer layer | **54** | 18 + 16 + 20 | `obtm_le_54` |

**The proof is computer-assisted.** The Lean kernel derives the bounds from the definition of the cube and from nine axioms. One axiom is the known theorem
that the 3×3×3 cube needs at most 20 moves. The other eight are results of complete computer searches in spaces of up to 28 trillion states. Lean does not
check these searches. Each of them was made with two programs that were written separately. `LIMITATIONS.md` lists what this leaves open.

The [companion repository](https://github.com/jamf999/rubik-4x4-gods-number-lower-bounds) contains a paper with lower bounds
(doi [10.5281/zenodo.25586961](https://doi.org/10.5281/zenodo.25586961)). With them, God's number of the 4×4×4 cube satisfies

30 ≤ BTM ≤ 49,  33 ≤ SSTM ≤ 51,  35 ≤ OBTM ≤ 54.

## What is new, and what is not

- The bounds 49 and 51 are lower than every bound by others that we found up to 24 December 2026.
- The bound 54 is **not new**. V. Kuznetsov claimed it in July 2026, and J. Byun, M. Lv and S. Seth have since claimed 53, 52 and 52. We have not checked
  these texts.
- The division into four stages comes from S. Chen (2013), and so does the choice among 2,048 ways to name the wings. The plan of the proof for OBTM was learned
  from Byun's work; Kuznetsov published it first.
- That 14 moves are enough for stage 3 in BTM, with compound moves such as R L′ (one block turn, up to a rotation of the whole cube), was published first by
  C.-H. Lee, on 20 December 2026. We found it independently a few days later.

Section 1.3 of the paper has the details and the references. Work on 48 moves in BTM continues; it is not part of this repository.

## Contents

| Path | Contents |
|---|---|
| `main.pdf`, `main.tex`, `refs.bib` | the paper; build it with `latexmk -pdf main.tex` |
| `lean/` | the formal proof; `lean/FUTURE.md` is a plan for checking more of the computations in Lean |
| `programs/` | the C++ and Python programs of the searches, with their log files; `programs/README.md` says which program belongs to which statement and axiom |
| `checks/` | short tests that the paper, the Lean files and the log files fit together; see `checks/README.md` |
| `scripts/` | small scripts that wrote one of the Lean files, a figure and a table of the paper, and the list `programs/MANIFEST.txt` |
| `DATA.md` | how to repeat the computations, with times and memory; sizes and checksums of the large files, which are not in this repository |
| `NUMBERS.md` | the source of every number in the paper |
| `LIMITATIONS.md` | what the proof takes for granted, and what was tested only in part |

## How to check the proof

**1. Play solutions (seconds).** These commands play saved solutions on a cube of 96 stickers and need only Python 3 (the last one also `zsh`):

```sh
(cd programs/upper/zg8_review    && ./finish.sh check)                    # 200 positions in BTM, at most 48 moves
(cd programs/upper/sstm51_review && python3 replay.py solutions.txt)      # 516 positions in SSTM, at most 50 moves
(cd programs/upper/btm49_review  && ./rerun.sh "$(mktemp -d)" quick)      # solutions for the second proof in BTM
```

**2. Build the Lean proof (minutes).** Install Lean 4.37.1 with [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake exe cache get    # compiled Mathlib; needs almost 8 GB of disk
lake build            # 1 to 2 minutes on an Apple M4, below 4 GB of memory
```

The last lines of the output are the reports of `#print axioms` for all main results.

**3. Run the checks (one minute).** `checks/run_all.sh` needs Python 3 with NumPy and a finished `lake build`. Among other things it repeats the first layers of every
search with the definitions from the Lean files, plays complete solutions in the Lean model, and compares the axioms with the list below. The results of the last run are in `checks/output/`.

**4. Repeat the searches (hours).** The second programs are enough to establish all axioms except the cited one. They take about seven hours on an Apple M4 with 16 GB of memory.
`DATA.md` has the commands.

## The Lean proof

**What Lean checks:** that the axioms below imply the bounds, for every position that can be reached by turns; that the lengths of the stages add up; that every
position at the end of one stage is a possible start of the next one; that a cube with joined edges and centres is a 3×3×3 cube; that each compound move
is one block turn followed by a rotation of the whole cube; that all notions in the axioms are invariant under the symmetries that the programs use; that the
short cuts of the searches are correct; and that the tables of the first programs describe the same cube.

**What Lean does not check:** the axioms themselves, that is, the programs and their results. Four propositions of the paper that connect the programs with
the axioms (3.2, 4.3, 4.4 and 4.5) are proved in the text only.

| File in `lean/` | Contents |
|---|---|
| `GodsNumber/` | the cube as permutations of 96 places, blocks and metrics, rotations, lower bounds |
| `UpperBounds/Moves.lean` | words of moves; turning the whole cube in the hand; compound moves |
| `UpperBounds/Stages.lean` | the goals of the stages and the sets of turns. All axioms are stated with these definitions |
| `UpperBounds/Axioms.lean` | the nine axioms for the three bounds, and nothing else |
| `UpperBounds/Wings.lean` | names of the wings, flipped edges, the last sign |
| `UpperBounds/Cube3.lean`, `UpperBounds/Cube3Data.lean` | stage 4: a cube with joined edges and centres is a 3×3×3 cube |
| `UpperBounds/Handoff.lean` | from the end of one stage to the start of the next |
| `UpperBounds/Main.lean` | the three bounds |
| `UpperBounds/Second.lean` | a second proof for BTM (`btm_le_49_second`) with a different treatment of the stages 1 and 2, and its three axioms |
| `UpperBounds/Search.lean` | why a search may split a distance by axes and stop before the last layer |
| `UpperBounds/SymTables.lean`, `UpperBounds/Symmetry.lean` | the symmetry reductions |
| `UpperBounds/Up4Data.lean`, `UpperBounds/Tables.lean` | the tables of the first programs (`programs/upper/up4.h`), and the proof that they describe the model |
| `UpperBounds/Audit.lean` | `#print axioms` for every main result |

The files in `GodsNumber/` come from the companion repository. They are unchanged except for one line: `Model.lean` imports two modules of Mathlib instead
of all of it, which makes the build faster. They prove the plain counting bounds 29 ≤ BTM, 32 ≤ SSTM and 35 ≤ OBTM without any axiom of this project; the theorems
`godsNumber_btm`, `godsNumber_sstm` and `godsNumber_obtm` in `UpperBounds/Main.lean` combine them with the upper bounds. The better lower bounds 30 and 33 are proved in the companion
repository.

### The axioms

Lean's own axioms `propext`, `Classical.choice` and `Quot.sound` are used throughout. `sorry` and `native_decide` do not occur. The project adds twelve axioms: nine for the
three bounds, and three for the second proof. The comment at each axiom names the programs and log files behind it.

| Axiom | Statement in words | Used for | Paper |
|---|---|---|---|
| `cube3_diameter` | The 3×3×3 cube needs at most 20 face turns (Rokicki, Kociemba, Davidson, Dethridge 2013) | all bounds | Theorem 3.11, cited |
| `btm_stage1` | From every state at most 7 block turns lead to a state with the special pair on two opposite faces from which stage 2 needs at most 8 turns | BTM | Computations 6.1, 6.2 |
| `btm_stage3` | Stage 3 needs at most 14 of the 33 turns | BTM, both proofs | Computation 5.2 |
| `obtm_columns` | From every target with wing sign 1 stage 2 needs at most 7 moves | OBTM | Computation 7.1 |
| `obtm_stage1` | Every state is within 11 moves of a target, or the stages 1 and 2 need at most 18 moves from it | OBTM | Computations 7.2, 7.3 |
| `obtm_stage3` | Stage 3 needs at most 16 turns | OBTM | Computation 5.1 |
| `sstm_columns7` | The same as `obtm_columns` for SSTM, for all three pairs | SSTM | Computation 8.1 |
| `sstm_stage1` | There are a set `Z` of columns from which stage 2 needs at most 9 turns and a set `U` of states such that: every state outside `U` is, for one of the three pairs, within 9 moves of a target or within 7 moves of a column in `Z`; from the states in `U` the stages 1 and 2 need at most 16 moves | SSTM | Computations 8.2, 8.4 to 8.6 |
| `sstm_stage3` | Stage 3 needs at most 15 turns | SSTM | Computation 5.1 |
| `btm2_stage1` | Stage 1 needs at most 7 block turns for the best of the three pairs | BTM, second proof | Computation 6.4 |
| `btm2_stage2` | Stage 2 needs at most 9 turns from each of the twelve patterns | BTM, second proof | Computation 6.5 |
| `btm2_last_move` | If stage 1 needs 7 moves, its last move can be chosen such that one move is saved later | BTM, second proof | Computation 6.6 |

"Stage 2 needs at most *n* turns" always means: for every way to pair the 24 wings one of the 2,048 ways to name them needs at most *n* turns.

Lean's report for the three bounds and the second proof:

    'Cube4.btm_le_49' depends on axioms: [propext, Classical.choice, Cube4.btm_stage1, Cube4.btm_stage3, Cube4.cube3_diameter, Quot.sound]
    'Cube4.obtm_le_54' depends on axioms: [propext, Classical.choice, Cube4.cube3_diameter, Cube4.obtm_columns, Cube4.obtm_stage1, Cube4.obtm_stage3, Quot.sound]
    'Cube4.sstm_le_51' depends on axioms: [propext, Classical.choice, Cube4.cube3_diameter, Cube4.sstm_columns7, Cube4.sstm_stage1, Cube4.sstm_stage3, Quot.sound]
    'Cube4.btm_le_49_second' depends on axioms: [propext, Classical.choice, Cube4.btm2_last_move, Cube4.btm2_stage1, Cube4.btm2_stage2, Cube4.btm_stage3, Cube4.cube3_diameter, Quot.sound]

## Use of AI tools

The Lean development, the programs, the text and the reviews were written with the assistance of Claude (Anthropic). The author chose the goals and directed the work. The first
computations and their rechecks were made by different AI agents. The formal proofs were checked by Lean, up to the axioms listed above.

## Licence

- **The paper** (`main.tex`, `main.pdf`, `refs.bib`) is licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) (CC BY 4.0); see `LICENSE-CC-BY-4.0.txt`.
- **Everything else** (the Lean project, the programs, the checks, the scripts, the logs and the documentation) is licensed under the MIT licence; see `LICENSE`.
- **One file by someone else:** `checks/lee_words.txt` is an unchanged copy of a file by Chi-Hsuan Lee (doi [10.5281/zenodo.25519972](https://doi.org/10.5281/zenodo.25519972)). It keeps its own licence, CC BY 4.0, and is not covered by `LICENSE`.

## Repository

Repository: <https://github.com/jamf999/rubik-4x4-gods-number-upper-bounds>
