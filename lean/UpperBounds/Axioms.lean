import UpperBounds.Stages

/-! # The computational axioms

This file contains the nine axioms behind the three bounds `btm_le_49`, `obtm_le_54` and `sstm_le_51`, and the definitions
in which the last one is stated.  There are three more axioms in the project, in `UpperBounds/Second.lean`, for a second
proof of the first bound.  Lean checks everything else.

Each axiom is the result of a complete computer search, except `cube3_diameter`, which is a published theorem.
The statements use only the definitions of `UpperBounds/Stages.lean` and of the cube model.  Each one says no more
than the main theorems need: upper bounds only, no layer sizes and no exact maxima.  They speak about abstract
states (a pairing of the wing places, centre colours, signs), as the searches do; that every real position is
covered by them is proved in `UpperBounds/Handoff.lean` and `UpperBounds/Main.lean`.

"Computation 6.1" and similar names refer to the statements of the paper (`main.tex` in the main folder).  Paths that begin
with `checks/` belong to that folder of this repository; all others are relative to `programs/upper/`.  "Recheck" names the
second program, which was written separately. -/
namespace Cube4

/-! ## The 3x3x3 cube -/

/-- **God's number of the 3x3x3 cube is at most 20.**  Every position that face turns make from the solved cube is
solved by at most 20 face turns.  (Turning only outer layers, the 4x4x4 is a 3x3x3: the four centres of a face stay
together, and so do the two wings of an edge.)

Not computed by us.  T. Rokicki, H. Kociemba, M. Davidson, J. Dethridge, The diameter of the Rubik's Cube group is
twenty, SIAM J. Discrete Math. 27 (2013), 1082-1105.  In the paper: Theorem 3.11. -/
axiom cube3_diameter : ∀ fs : List Block, (∀ b ∈ fs, IsFace b) → SolvableIn IsFace 20 (applyAll fs start)

/-! ## BTM -/

/-- **BTM, stage 1 leads to good columns in at most 7 moves.**  From every colouring of the centres and either wing
sign, at most 7 block turns (and a rotation) bring the colours B and F to the faces B and F, in such a way that
stage 2 then needs at most 8 of its 47 moves, however the wings are paired.

Two computations: the list of 6,125 classes of start columns that are good for 8 moves (Computation 6.1), and the distances
of all 1,325,171,647,800 states to that list, which are at most 7 (Computation 6.2).
Programs: `merge12/stage2z.cpp`, `paper_combo/pilot/coverz_desc.cpp`, `paper_combo/pilot/colgood.cpp`,
`paper_combo/pilot/s1p_metric.cpp`.  Logs: `paper_combo/pilot/logs/coverz_desc_btm_8.log`,
`paper_combo/pilot/logs/colgood_btm_8.log`, `paper_combo/pilot/logs/build_BTM_zg8.log`.
Recheck: `zg8_review/reach.cpp`, `zg8_review/prove.cpp`, `zg8_review/table.cpp`; logs
`zg8_review/logs/prove_covered.log`, `zg8_review/logs/table.log`. -/
axiom btm_stage1 : ∀ c p, Balanced c →
  Reach1 (MovesOf IsBTM) 7 (fun c' p' => OnAxis c' 2 2 ∧ Good (· ∈ T47) 8 2 c' p') c p

/-- **BTM, merged stage 3 needs at most 14 of its 33 moves.**

Computation 5.2.  With the 29 moves without compounds the maximum is 15, attained by 224 of the
28,165,294,080,000 states (Computation 5.1), and each of these 224 states is solved by at most 14 of the 33 moves.
Programs: `merged_stage3.cpp`, `btm_compound/dist33.cpp`.  Logs: `full_run_D15.log`,
`btm_compound/logs/dist33_selftest_224.log`.  Recheck: `ms3_review/` (log `ms3_review/logs/btm_run.log`) for the
224 states, `btm49_review/s3.cpp` (log `btm49_review/logs/s3_solve_old15.log`) for their solutions.
The direct search with 33 moves, `merged_stage3_btmc.cpp` (Remark 5.3), is a single run and is not needed.
For the 29 moves the numbers of states agree with those that T. Rokicki published in 2015 (`checks/published_counts.py`).  C.-H. Lee published
first, on 20 December 2026, that 14 moves are enough; we found it independently a few days later.  Lee's words solve the 224 states, too (`checks/lee_words.py`). -/
axiom btm_stage3 : Stage3 (· ∈ T33) 14

/-! ## OBTM -/

/-- **OBTM, the 24 start columns with sign 1 are good for 7 moves.**

Computation 7.1.  V. Kuznetsov and J. Byun stated the same in 2026.  Program: `paper_combo/families.cpp`.
Logs: `paper_combo/logs/families_obtm7_long.log`, `paper_combo/logs/families_obtm7_common.log`.
Recheck: `obtm54_review/b7.cpp`; logs `obtm54_review/logs/b7_even7.log`, `obtm54_review/logs/b7_common7.log`. -/
axiom obtm_columns : ∀ c, Balanced c → Target 2 c 1 → Good (MovesOf IsOBTM) 7 2 c 1

/-- **OBTM, stage 1.**  Every state is within 11 moves of a target, or stages 1 and 2 together need at most 18 moves
from it, however the wings are paired.

Computations 7.2 and 7.3.  The states that are not within 11 moves of a target form 17,470 classes; for each of
them there are words of 12 moves to targets from which stage 2 needs at most 6 moves.
Distances: program `paper_combo/stage1p_table.cpp`, log `paper_combo/logs/s1pt_build.log`; recheck `obtm54_review/s1p.cpp`,
log `obtm54_review/logs/s1p_build.log`.
Certificates: there are two separate computations, and each of them covers all 17,470 classes.
First program `paper_combo/rowcert.cpp` (4,714,093 words), script `paper_combo/run_obtm54.sh`, log
`paper_combo/pilot/logs/rowcert_obtm_all.log`.  Second program `obtm54_review/cert.cpp`, logs `obtm54_review/logs/cert_own_1.log`
to `obtm54_review/logs/cert_own_4.log`; it also confirmed all certificates of the first program, log
`paper_combo/pilot/logs/obtm_rv_cert_author_all.log`.
The numbers of states at each distance agree with those that S. Chen published in 2015, and the numbers of classes with those
that V. Kuznetsov published in 2026 (`checks/published_counts.py`). -/
axiom obtm_stage1 : ∀ c p, Balanced c →
  Reach1 (MovesOf IsOBTM) 11 (Target 2) c p ∨ Good (MovesOf IsOBTM) 18 2 c p

/-- **OBTM, merged stage 3 needs at most 16 of its 20 moves.**

Computation 5.1.  Program: `merged_stage3.cpp`; log `full_run_obtm_D16.log`.
Recheck: `ms3_review/`; log `ms3_review/logs/obtm_run.log`.
The numbers of states agree with those that T. Rokicki published in 2015 (`checks/published_counts.py`). -/
axiom obtm_stage3 : Stage3 (· ∈ T20o) 16

/-! ## SSTM

The first programs are described in `paper_combo/pilot/README.md`, and the recheck in `sstm51_review/README.md`.  An earlier
version of the proof used three more routes of stage 1.  Therefore some logs of the first programs have 15,965 classes in
place of the 16,021 classes below. -/

/-- **SSTM, the start columns with sign 1 and one of the 12 patterns are good for 7 moves.**

Computation 8.1.
Program: `paper_combo/pilot/famtable.cpp`; log `paper_combo/pilot/logs/famtable_SSTM_7.log`.
Recheck: `sstm51_review/cert.cpp`, called with the word `lemma`;
log `sstm51_review/logs/lemma.log`. -/
axiom sstm_columns7 : ∀ P c, Balanced c → Target P c 1 → Good (MovesOf IsSSTM) 7 P c 1

/-- **First part of `sstm_stage1`: the columns that are good for 9 turns.**  `Z` is a set of start columns of stage 2; every
column in it is good for 9 of the 28 turns.

Computation 8.2.  `Z` consists of 7,686 of the 30,472 classes, 417,528 of the 1,801,800 columns.
Programs: `merge12/stage2z.cpp` (states within 9 turns), `paper_combo/pilot/coverz_desc.cpp` (search for bad pairings, 40
minutes), `paper_combo/pilot/colgood.cpp`; script `paper_combo/pilot/run_sstm51.sh`.
Logs: `paper_combo/pilot/logs/s2z_sstm_all9.log`, `paper_combo/pilot/logs/coverz_desc_sstm_9.log`,
`paper_combo/pilot/logs/colgood_sstm_9.log`.
Recheck: `sstm51_review/zcol.cpp`; logs `sstm51_review/logs/z9_read.log`, `sstm51_review/logs/z9_prove.log`. -/
def Columns9 (Z : Fin 3 → Colours → ℤˣ → Prop) : Prop := ∀ P c p, Z P c p → Good (· ∈ T28s) 9 P c p

/-- **Second part of `sstm_stage1`: the two routes of stage 1.**  From every state one of two routes is short enough for one
of the three pairs of colours, or the state is in the set `U`.  The routes are 9 moves to one of the 12 patterns with wing
sign 1, and 7 moves to a column in `Z`.

Computations 8.4 and 8.5.  `U` consists of 16,021 of the 6,902,491,710 classes of states, 3,056,832 states.
Programs: `paper_combo/pilot/s1p_metric.cpp` (distances) and `paper_combo/pilot/scan2.cpp`; script
`paper_combo/pilot/run_sstm51.sh`.  Logs: `paper_combo/pilot/logs/build_SSTM_p12_le9.log`,
`paper_combo/pilot/logs/build_SSTM_zg9.log`; the scan with exactly these two routes: `checks/output/two_routes.txt` and
`paper_combo/pilot/logs/sstm51_extra56.log`.
Recheck: `sstm51_review/scan.cpp`; logs `sstm51_review/logs/layers_p12.log`, `sstm51_review/logs/layers_z9.log`,
`sstm51_review/logs/cover_min.log`. -/
def Routes16 (Z : Fin 3 → Colours → ℤˣ → Prop) (U : Colours → ℤˣ → Prop) : Prop := ∀ c p, Balanced c →
  (∃ P, Reach1 (MovesOf IsSSTM) 9 (Target P) c p ∨
    Reach1 (MovesOf IsSSTM) 7 (fun c' p' => OnAxis c' P 2 ∧ Z P c' p') c p) ∨ U c p

/-- **Third part of `sstm_stage1`: the certificates.**  From every state in `U` the stages 1 and 2 together need at most 16
moves, however the wings are paired.

Computation 8.6.  For each of the 16,021 classes there are words of 10 or 11 moves to targets, 972,434 words in all, such that no pairing
is bad for the wing sets that stay unreached with 6 or 5 further moves.
For 15,965 classes: program `paper_combo/pilot/rowcert_t.cpp`, logs `paper_combo/pilot/logs/rowcert_t_SSTM_16_chunk_aa.log`
to `paper_combo/pilot/logs/rowcert_t_SSTM_16_chunk_ad.log`; recheck `sstm51_review/cert.cpp`, log
`sstm51_review/logs/cert_check.log`.
For the other 56 classes: program `sstm51_review/cert.cpp`, words `sstm51_review/extra56_words.txt`, log
`sstm51_review/logs/cert_own.log`; recheck: `paper_combo/pilot/cert_t.cpp` confirms these certificates,
and `paper_combo/pilot/rowcert_t.cpp` finds others; log
`paper_combo/pilot/logs/sstm51_extra56.log`.
That no class of `U` is missing: `sstm51_review/logs/cert_match_min.log`. -/
def Certificates16 (U : Colours → ℤˣ → Prop) : Prop := ∀ c p, U c p → ∃ P, Good (MovesOf IsSSTM) 16 P c p

/-- **SSTM, stages 1 and 2.**  There are a set `Z` of columns that are good for 9 turns, and a set `U` that contains every
state without a short route, such that the stages 1 and 2 need at most 16 moves from the states in `U`.

The sources are given at the three parts.  They are joined in one axiom because the two sets occur in two parts each.
`sstm_stage1_iff` in `UpperBounds/Main.lean` shows that the axiom says no more than one sentence without these sets.

An earlier proof used two more routes, 5 + 11 and 6 + 10 moves, which leave 15,965 classes.  The review recomputed it in
full and found that these routes are not needed if 56 more classes get certificates. -/
axiom sstm_stage1 : ∃ Z U, Columns9 Z ∧ Routes16 Z U ∧ Certificates16 U

/-- **SSTM, merged stage 3 needs at most 15 of its 20 moves.**

Computation 5.1.  Program: `merged_stage3.cpp`; log `full_run_sstm.log`.
Recheck: `ms3_review/`; log `ms3_review/logs/sstm_run.log`.
The numbers of states agree with those that T. Rokicki published in 2015 (`checks/published_counts.py`). -/
axiom sstm_stage3 : Stage3 (· ∈ T20s) 15

end Cube4
