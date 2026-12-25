# A plan for replacing axioms by checked certificates

The project has 12 axioms: nine for the three bounds, and three that only the second proof for BTM uses.  Each of them is a finite
statement about the definitions in `UpperBounds/Stages.lean`, so each could in principle be proved.  This file describes how that could
be done, in which order, and what is missing.  Nothing described here exists yet.

## What kind of checker

A proof by `decide +kernel` is out of reach for all of the axioms as they stand: each of them speaks about at least
hundreds of billions of pairings, colourings or positions.  The realistic way is a *verified checker*:

1. a program `check : Data → Bool` written in Lean, with a theorem `check d = true → (the statement of the axiom)`;
2. the data `d`, a certificate, read from a file;
3. a run of the compiled program.

The statement `check d = true` then replaces the axiom.  It can be entered as an axiom, or through `native_decide`; in both cases
the Lean compiler has to be trusted for this one evaluation, but no longer any C++ program, nor the paper proofs of
Propositions 3.2 and 4.3 to 4.5.  Only the smallest cases have a chance to be evaluated by the kernel itself.

## The five kinds of axioms

| Kind | Axioms | Certificate | Size | Difficulty |
|---|---|---|---|---|
| A. single states are good | parts of `obtm_stage1` and `sstm_stage1` (`Certificates16`); `btm2_last_move` | words for each class | 17,470 classes with 4,714,093 words; 16,021 classes with 972,434 words; 882,760 solutions for 617,245 pairings | low |
| B. columns are good | `obtm_columns`, `sstm_columns7`, `btm2_stage2`, parts of `btm_stage1` and `sstm_stage1` (`Columns9`) | none needed for the 6 columns of `obtm_columns` and of `sstm_columns7`; words for each class otherwise | 6, 6, 5,856, 6,125 and 7,686 classes of columns | low for the first two, medium for the others |
| C. distances in stage 1 | parts of `btm_stage1`, `obtm_stage1` and `sstm_stage1` (`Routes16`); `btm2_stage1` | a table of distances | 6,902,491,710 classes (`btm2_stage1`: far fewer) | medium |
| D. stage 3 | `btm_stage3`, `obtm_stage3`, `sstm_stage3` | none known that is short | 440,113,212,144 classes | high |
| E. the 3×3×3 cube | `cube3_diameter` | none known that is short | about 35 CPU years in 2010 | not planned |

### A. Single states: the certificates that exist

The statement for one state is `Good (MovesOf M) n P c p`.  The certificate is a list of words.  A checker

- computes the sets of wing sets that are reached from a target with at most 5 or 6 moves (a breadth-first search of some millions of
  states, once for each of the 12 patterns);
- runs each word from `c`, checks that it ends at a target, and takes back the wing sets that are reached from there;
- shows that no pairing has all its 2,048 legal sets among those that are left: by counting if fewer than 2,048 are left, otherwise by the
  search of Section 4.3 of the paper.

To be proved: the reformulation by wing sets (Propositions 3.2 and 4.3), the two rules of the search (Proposition 4.4) and
Proposition 4.5.  All four have short proofs in the paper.

In C++ the second programs check the words for the 17,470 classes in OBTM, where counting is always enough, in 142 seconds, and those for the 16,021
classes in SSTM, where the search is always necessary, in about 20 minutes.  A checker that is a hundred times slower would need four hours for the first
and one or two days for the second.  All these certificates exist: for OBTM the file `obtm_s1_all/certs_all17470.txt` in the data folder (195 MB, see
`DATA.md`), and for SSTM the files `sstm51_scan/rc16/*.certs_*` in the same folder and `programs/upper/sstm51_review/extra56_words.txt`.

`btm2_last_move` is of the same kind.  Its list of solutions exists (the data file `btmc_depth14/cert_all.txt.gz`, see `DATA.md`), but the checker also
has to show that the 617,245 pairings are the only exceptions, and that stage 3 needs at most 13 turns after each solution.

### B. Columns

`obtm_columns` and `sstm_columns7` speak about 6 columns up to symmetry.  The reached wing sets can be computed inside the
checker (the last layer need not be stored), and then the search of A is applied.  **This is the best first step.**

For the long lists of columns a direct computation would need the whole space of 4,872,348,280,800 pairs of a wing set and a column.
A certificate avoids this: for one column a list of words that lead to other columns, together with the sets that are reached from those with
few moves.  Such certificates have not been made yet.

### C. Stage 1

Let `f` be a function from states to numbers with two properties: `f x = 0` only if `x` is a goal, and if `f x > 0`, then some move leads to a
state with a smaller value.  Then `x` is within `f x` moves of a goal.  So a table of `f` is a certificate, and checking it needs no
breadth-first search: for each class one move has to be found.  Some of these tables exist (up to 1.8 GB, see `DATA.md`); the others can be
made again in a few minutes.

`Routes16` needs one more step: a run through all classes that are not within 9 moves of a target, with all arrangements of the colours of the
second and the third pair.  In C++ this takes less than five minutes.

To be proved: that every state is equivalent to one with an entry in the table.  The symmetries are ready (`Reach1.sym48`,
`Reach1.recolour`); the numbering of the classes is not.

### D. Stage 3

The same idea would need a table with 440 billion entries.  The programs avoid it: they keep only the states within 10 or 11 moves and
the few states that are farther away than 13 to 15 moves.  The mathematics behind this is proved (`Search.not_within_axes`,
`Search.last_layer`, `Search.within_add`, `Near3.sym`, `Start3.sym`), so what is missing is a verified program of the same kind.  It would
have to be fast: the C++ programs need between half an hour and three hours on ten threads.

For `btm_stage3` there is one more step, which is small: solutions of at most 14 turns for the 224 states at distance 15.

### E. The 3×3×3 cube

This is a theorem of the literature with a very large computation behind it.  It should stay a cited axiom.

## What is ready

- `Good.sym`, `Good.column` and `Good.recolour`: one member of a class of columns is enough.
- `Reach1.sym`, `Reach1.sym48` and `Reach1.recolour`: the same for stage 1; `Near3.sym` and `Start3.sym`: the same for stage 3.
- `Search`: the short cuts of the searches, for arbitrary state spaces.
- `sstm_stage1` is already divided into the three statements `Columns9`, `Routes16` and `Certificates16`, one for each of the kinds B, C and A.
- `up4_moves`, `up4_sym`, `up4_class`, `up4_partner`, `up4_face`, `up4_patterns` and the theorems on the move sets: the tables of the first
  programs agree with the model, so lists that these programs wrote can be translated.

## Suggested order

1. Propositions 3.2 and 4.3 to 4.5 in Lean.
2. A checker for `obtm_columns` and `sstm_columns7`.
3. The certificates for the 17,470 classes in OBTM, then those for the 16,021 classes in SSTM.
4. A checker for tables of stage 1.  After this step `obtm_stage1` and `obtm_columns` are settled, and D and E are all that remains for OBTM.
5. Certificates for the good columns.  Then only D and E remain for all three bounds.
