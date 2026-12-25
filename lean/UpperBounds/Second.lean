import UpperBounds.Main

/-! # A second proof of the bound 49 for block turns

This proof is older and longer than `btm_le_49`.  It shares merged stage 3 (`btm_stage3`) and the 3x3x3 theorem with it,
but reaches the goal of stage 2 in another way, with computations of its own.  Its three axioms are in this file, so
that the axioms of the main theorems stay together in `UpperBounds/Axioms.lean`.

Stage 1 brings the pair `P` of opposite colours to the faces B and F in one of the 12 patterns (`End1`), for the best of the
three pairs.  Let `d` be the number of moves this takes.

* If `d ≤ 6`, stage 2 needs at most 9 moves and merged stage 3 at most 14: together 6 + 9 + 14 = 29.
* If `d = 7`, look at the position before the last move.  Either one of its last moves leads to a stage 2 of at most
  8 moves (7 + 8 + 14 = 29), or one of them leads to a stage 2 of 9 moves after which merged stage 3 needs at most 13
  (7 + 9 + 13 = 29). -/
namespace Cube4
open Equiv

/-- the goal of stage 1 in this proof: the pair `P` is on the faces B and F, in one of the 12 patterns -/
def End1 (P : Fin 3) (c : Colours) (_ : ℤˣ) : Prop := OnAxis c P 2 ∧ InP12 c P

/-- **Stage 1 needs at most 7 block turns for the best of the three pairs.**

Computation 6.4.  One given pair can need 8 moves (192 of its 51,482,970 states), but never all three pairs at once.
Program: `stages.cpp`; log `upper_stages.log`.  Recheck: `btm49_review/stage1.h` (log
`btm49_review/logs/stage1_dist.log`), `merge12_review/s1rule.cpp` (log `merge12_review/logs/s1_btm_p12.log`). -/
axiom btm2_stage1 : ∀ c p, Balanced c → ∃ P, Reach1 (MovesOf IsBTM) 7 (End1 P) c p

/-- **Stage 2 needs at most 9 of its 47 moves** from every start column with one of the 12 patterns.

Computation 6.5.  Programs: `merge12/stage2z.cpp`, `merge12/coverz.cpp`; logs `merge12/logs/m12_s2z_ext47_btm.log`,
`merge12/logs/m12_cover_ext47_btm_9.log`.  Recheck: `merge12_review/labels.cpp` (log
`merge12_review/logs/labels_btm47_p12_9.log`), `btm49_review/bad.cpp` (log `btm49_review/logs/bad_cover_9.log`). -/
axiom btm2_stage2 : ∀ P c p, Balanced c → End1 P c p → Good (· ∈ T47) 9 P c p

/-- **The position before the last move of a stage 1 of 7 moves.**  Let `g` be one block turn, but not zero, away from
the end of stage 1.  Then one block turn and at most 8 moves of stage 2 lead to the goal of stage 2; or one block turn and
at most 9 moves of stage 2 lead to a position from which merged stage 3 needs at most 13 moves.

Computation 6.6.  There are 15,056 cases; the first alternative fails for exactly 617,245 positions
(centres and pairing of the wings), and for these there is a list of 882,760 solutions that settle the second one.
Programs: `btm_compound/bad12.cpp`, `btm_compound/rescue.cpp`, `btm_compound/verify33.cpp`; logs
`btm_compound/logs/bad12_scan.log`, `btm_compound/logs/rescue.log`, `btm_compound/logs/verify33_cert.log`.
Recheck: `btm49_review/bad.cpp`, `btm49_review/cert.cpp`, `btm49_review/s3.cpp`; logs `btm49_review/logs/compare_bad.log`,
`btm49_review/logs/cert_union.log`. -/
axiom btm2_last_move : ∀ g ∈ Phys, ∀ P, ¬Reach1 (MovesOf IsBTM) 0 (End1 P) (colours g) (Perm.sign (g 1)) →
  Reach1 (MovesOf IsBTM) 1 (End1 P) (colours g) (Perm.sign (g 1)) →
  ∃ w₁ ρ₁ w₂ ρ₂, Word (MovesOf IsBTM) 1 w₁ ∧ Rot ρ₁ ∧ Rot ρ₂ ∧
    (Word (· ∈ T47) 8 w₂ ∧ AtGoal2 (ρ₂ * run w₂ * (ρ₁ * run w₁ * g)) ∨
      Word (· ∈ T47) 9 w₂ ∧ Ready (· ∈ T33) 13 (ρ₂ * run w₂ * (ρ₁ * run w₁ * g)))

/-- the turns of a word, and then a rotation, lead to a position that is solved in `k` moves -/
theorem word_solves {ok : Block → Prop} (hok : Regrip ok) {T : Turn → Prop} (hT : ∀ m, T m → OneMove ok m) {n k w ρ g}
    (hw : Word T n w) (hρ : Rot ρ) (h : SolvableIn ok k (act (ρ * run w * g) start)) : SolvableIn ok (n + k) (act g start) := by
  refine (solvable_run hok w (fun m hm => hT m (hw.1 m hm)) (n := k) ?_).mono (Nat.add_le_add_right hw.2 k)
  refine solvable_rot hok hρ ?_
  rwa [← act_mul, ← act_mul]
theorem word_phys {w ρ g} (hρ : Rot ρ) (hg : g ∈ Phys) : ρ * run w * g ∈ Phys :=
  Phys.mul_mem (Phys.mul_mem hρ.phys (run_phys w)) hg

/-- **Every position of the 4x4x4 cube is solved in at most 49 block turns, by the case split**: stages 1, 2 and 3
together need at most 29 moves, and the 3x3x3 cube 20. -/
theorem btm_le_49_second (s : State) (hs : Reachable s) : SolvableIn IsBTM 49 s := by
  obtain ⟨g, hg, rfl⟩ := reachable_phys hs
  have s3 : ∀ q ∈ Phys, AtGoal2 q → SolvableIn IsBTM (14 + 20) (act q start) := fun q hq h =>
    stage3_solves regrip_btm (fun _ => IsFace.btm) (fun _ h => h) T33_btm btm_stage3 cube3_diameter hq h
  have s23 : ∀ q ∈ Phys, ∀ P, End1 P (colours q) (Perm.sign (q 1)) → SolvableIn IsBTM (9 + (14 + 20)) (act q start) :=
    fun q hq P h => good_solves regrip_btm T47_btm hq (btm2_stage2 P _ _ (colours_balanced q) h) s3
  obtain ⟨P, w, hw, ρ, hρ, hend⟩ := btm2_stage1 _ (Perm.sign (g 1)) (colours_balanced g)
  have hmv : ∀ m, MovesOf IsBTM m → OneMove IsBTM m := fun _ => MovesOf.oneMove
  -- the case of at most six moves
  have short : ∀ u : List Turn, Word (MovesOf IsBTM) 6 u → ∀ R, Rot R →
      End1 P (colours (R * run u * g)) (Perm.sign ((R * run u * g) 1)) → SolvableIn IsBTM 49 (act g start) :=
    fun u hu R hR h => word_solves regrip_btm hmv hu hR (s23 _ (word_phys hR hg) P h)
  have hend' : End1 P (colours (ρ * run w * g)) (Perm.sign ((ρ * run w * g) 1)) := by rwa [colours_mul]
  by_cases h6 : w.length ≤ 6
  · exact short w ⟨hw.1, h6⟩ ρ hρ hend'
  -- seven moves: `u` are the first six, `m` is the last one
  obtain ⟨u, m, rfl⟩ : ∃ u m, w = u ++ [m] := by
    have hne : w ≠ [] := by rintro rfl; exact h6 (Nat.zero_le _)
    exact ⟨w.dropLast, w.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hu : Word (MovesOf IsBTM) 6 u := ⟨fun x hx => hw.1 x (by simp [hx]), by
    have := hw.2; rw [List.length_append] at this; simp at this; omega⟩
  have hm : MovesOf IsBTM m := hw.1 m (by simp)
  have hq := Phys.mul_mem (run_phys u) hg
  by_cases h0 : Reach1 (MovesOf IsBTM) 0 (End1 P) (colours (run u * g)) (Perm.sign ((run u * g) 1))
  · obtain ⟨v, hv, R, hR, h⟩ := h0
    have : v = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hv.2)
    subst this
    refine short u hu R hR ?_
    have h' : End1 P (moveC R (colours (run u * g))) (Perm.sign (R 1) * Perm.sign ((run u * g) 1)) := by
      simpa [run] using h
    rw [mul_assoc, colours_mul]; exact h'
  · have h1 : Reach1 (MovesOf IsBTM) 1 (End1 P) (colours (run u * g)) (Perm.sign ((run u * g) 1)) := by
      refine ⟨[m], ⟨by simpa using hm, by simp⟩, ρ, hρ, ?_⟩
      have e : ρ * run [m] * (run u * g) = ρ * run (u ++ [m]) * g := by rw [run_append]; group
      show End1 P (moveC _ _) (Perm.sign _ * _)
      rw [← colours_mul, e]; exact hend'
    obtain ⟨w₁, ρ₁, w₂, ρ₂, k1, r1, r2, h⟩ := btm2_last_move _ hq P h0 h1
    have q1 := word_phys (w := w₁) r1 hq
    have q2 := word_phys (w := w₂) r2 q1
    have six : ∀ {k}, SolvableIn IsBTM k (act (run u * g) start) → SolvableIn IsBTM (6 + k) (act g start) := fun h =>
      word_solves regrip_btm hmv hu Rot.one (by rwa [one_mul])
    rcases h with ⟨k2, h⟩ | ⟨k2, h⟩
    · exact six (word_solves regrip_btm hmv k1 r1 (word_solves regrip_btm T47_btm k2 r2 (s3 _ q2 h)))
    · exact six (word_solves regrip_btm hmv k1 r1 (word_solves regrip_btm T47_btm k2 r2
        (ready_solves regrip_btm (fun _ => IsFace.btm) (fun _ h => h) T33_btm cube3_diameter q2 h)))

end Cube4
