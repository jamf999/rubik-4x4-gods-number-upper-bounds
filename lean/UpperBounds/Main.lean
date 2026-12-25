import UpperBounds.Handoff
import UpperBounds.Axioms

/-! # God's number of the 4x4x4: upper bounds

`btm_le_49`, `obtm_le_54` and `sstm_le_51`: every reachable position is solved in at most 49 block turns, 54
outer-block turns, 51 single-slice turns.  Each of them uses two or three computational axioms of
`UpperBounds/Axioms.lean` and the 3x3x3 theorem `cube3_diameter`; `UpperBounds/Audit.lean` shows which. -/
namespace Cube4
open Equiv

/-! ## Every turn that a stage may use is one move, up to a rotation -/

instance : DecidablePred IsBTM := fun b => by unfold IsBTM; infer_instance
instance : DecidablePred IsSSTM := fun b => by unfold IsSSTM; infer_instance
instance : DecidablePred IsOBTM := fun b => by unfold IsOBTM; infer_instance

theorem oneMove_of {ok : Block → Prop} {m : Turn} (h : ∃ lo hi t k : Fin 4, ok ⟨m.1, lo, hi, t⟩ ∧
    ∀ l : Fin 4, m.2 l = k + if lo ≤ l ∧ l ≤ hi then t else 0) : OneMove ok m := by
  obtain ⟨lo, hi, t, k, h1, h2⟩ := h
  exact ⟨⟨m.1, lo, hi, t⟩, h1, k, Prod.ext rfl (funext h2)⟩
/-- the compound moves R L', R' L, U D', U' D are one block turn each: the two inner layers are turned the other way,
and then the whole cube is turned -/
theorem compound_eq : ∀ a : Fin 3, ∀ t l : Fin 4, (if l = 0 ∨ l = 3 then t else 0) = t + (Block.mk a 1 2 (-t)).vec l := by
  decide
theorem compounds_btm : ∀ m ∈ compounds 0 ++ compounds 1, OneMove IsBTM m := by
  have h : ∀ m ∈ compounds 0 ++ compounds 1, ∃ lo hi t k : Fin 4, IsBTM ⟨m.1, lo, hi, t⟩ ∧
    ∀ l : Fin 4, m.2 l = k + if lo ≤ l ∧ l ≤ hi then t else 0 := by decide +kernel
  exact fun m hm => oneMove_of (h m hm)
theorem T47_btm : ∀ m ∈ T47, OneMove IsBTM m := by
  have h : ∀ m ∈ T47, ∃ lo hi t k : Fin 4, IsBTM ⟨m.1, lo, hi, t⟩ ∧
    ∀ l : Fin 4, m.2 l = k + if lo ≤ l ∧ l ≤ hi then t else 0 := by decide +kernel
  exact fun m hm => oneMove_of (h m hm)
theorem T33_btm : ∀ m ∈ T33, OneMove IsBTM m := fun m hm =>
  T47_btm m (by unfold T47; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hm)))
theorem T20o_obtm : ∀ m ∈ T20o, OneMove IsOBTM m := by
  have h : ∀ m ∈ T20o, ∃ lo hi t k : Fin 4, IsOBTM ⟨m.1, lo, hi, t⟩ ∧
    ∀ l : Fin 4, m.2 l = k + if lo ≤ l ∧ l ≤ hi then t else 0 := by decide +kernel
  exact fun m hm => oneMove_of (h m hm)
theorem T28s_sstm : ∀ m ∈ T28s, OneMove IsSSTM m := by
  have h : ∀ m ∈ T28s, ∃ lo hi t k : Fin 4, IsSSTM ⟨m.1, lo, hi, t⟩ ∧
    ∀ l : Fin 4, m.2 l = k + if lo ≤ l ∧ l ≤ hi then t else 0 := by decide +kernel
  exact fun m hm => oneMove_of (h m hm)
theorem T20s_sstm : ∀ m ∈ T20s, OneMove IsSSTM m := fun m hm =>
  T28s_sstm m (by unfold T28s; simp only [List.mem_append]; exact Or.inl (Or.inl hm))

/-! ## Stages 1 and 2 for real positions -/

/-- **Stage 1.**  If `n` turns lead from the centres and the wing sign of `g` to `goal`, and every position with
`goal` is solved in `k` moves, then `g` is solved in `n + k` moves. -/
theorem reach_solves {ok : Block → Prop} (hok : Regrip ok) {T : Turn → Prop} (hT : ∀ m, T m → OneMove ok m)
    {n k goal g} (hg : g ∈ Phys) (h : Reach1 T n goal (colours g) (Perm.sign (g 1)))
    (hk : ∀ q ∈ Phys, goal (colours q) (Perm.sign (q 1)) → SolvableIn ok k (act q start)) :
    SolvableIn ok (n + k) (act g start) := by
  obtain ⟨w, hw, ρ, hρ, hgoal⟩ := h
  refine (solvable_run hok w (fun m hm => hT m (hw.1 m hm)) (n := k) ?_).mono (Nat.add_le_add_right hw.2 k)
  refine solvable_rot hok hρ ?_
  rw [← act_mul, ← act_mul]
  refine hk _ (Phys.mul_mem (Phys.mul_mem hρ.phys (run_phys w)) hg) ?_
  rwa [colours_mul, Pi.mul_apply, map_mul]

/-- **Stage 2.**  If the centres and the wing sign of `g` are good for `n` turns, and every position at the goal of
stage 2 is solved in `k` moves, then `g` is solved in `n + k` moves. -/
theorem good_solves {ok : Block → Prop} (hok : Regrip ok) {T : Turn → Prop} (hT : ∀ m, T m → OneMove ok m)
    {n k P g} (hg : g ∈ Phys) (h : Good T n P (colours g) (Perm.sign (g 1)))
    (hk : ∀ q ∈ Phys, AtGoal2 q → SolvableIn ok k (act q start)) : SolvableIn ok (n + k) (act g start) := by
  obtain ⟨φ, h1, h2, w, hw, ρ, hρ, hgoal⟩ := h (pairing g) (pairing_ok g)
  refine (solvable_run hok w (fun m hm => hT m (hw.1 m hm)) (n := k) ?_).mono (Nat.add_le_add_right hw.2 k)
  refine solvable_rot hok hρ ?_
  rw [← act_mul, ← act_mul]
  refine hk _ (Phys.mul_mem (Phys.mul_mem hρ.phys (run_phys w)) hg) ⟨P, (ρ * run w) 1 * φ, ?_, ?_, ?_⟩
  · rw [pairing_mul, ← h1]; group
  · rw [map_mul, h2, Pi.mul_apply (ρ * run w) g, map_mul]
  · rwa [colours_mul]

/-! ## The three bounds -/

/-- **Every position of the 4x4x4 cube is solved in at most 49 block turns: 7 + 8 + 14 + 20.** -/
theorem btm_le_49 (s : State) (hs : Reachable s) : SolvableIn IsBTM 49 s := by
  obtain ⟨g, hg, rfl⟩ := reachable_phys hs
  have s3 : ∀ q ∈ Phys, AtGoal2 q → SolvableIn IsBTM (14 + 20) (act q start) := fun q hq h =>
    stage3_solves regrip_btm (fun _ => IsFace.btm) (fun _ h => h) T33_btm btm_stage3 cube3_diameter hq h
  exact reach_solves regrip_btm (fun _ => MovesOf.oneMove) hg (btm_stage1 _ _ (colours_balanced g))
    (k := 8 + (14 + 20)) fun q hq h => good_solves regrip_btm T47_btm hq h.2 s3

/-- **Every position of the 4x4x4 cube is solved in at most 54 outer-block turns: 18 + 16 + 20.** -/
theorem obtm_le_54 (s : State) (hs : Reachable s) : SolvableIn IsOBTM 54 s := by
  obtain ⟨g, hg, rfl⟩ := reachable_phys hs
  have s3 : ∀ q ∈ Phys, AtGoal2 q → SolvableIn IsOBTM (16 + 20) (act q start) := fun q hq h =>
    stage3_solves regrip_obtm (fun _ => IsFace.obtm) T20o_sub T20o_obtm obtm_stage3 cube3_diameter hq h
  rcases obtm_stage1 _ (Perm.sign (g 1)) (colours_balanced g) with h | h
  · refine reach_solves regrip_obtm (fun _ => MovesOf.oneMove) hg h (k := 7 + (16 + 20)) fun q hq h => ?_
    have hp : Perm.sign (q 1) = 1 := h.2.2.2
    refine good_solves regrip_obtm (fun _ => MovesOf.oneMove) hq (P := 2) ?_ s3
    rw [hp] at h ⊢; exact obtm_columns _ (colours_balanced q) h
  · exact good_solves regrip_obtm (fun _ => MovesOf.oneMove) hg h s3

/-- a larger goal is not farther away -/
theorem Reach1.weaken {T n} {G G' : Colours → ℤˣ → Prop} {c p} (h : ∀ c p, G c p → G' c p) (hr : Reach1 T n G c p) :
    Reach1 T n G' c p := by
  obtain ⟨w, hw, ρ, hρ, hg⟩ := hr
  exact ⟨w, hw, ρ, hρ, h _ _ hg⟩

/-- **What `sstm_stage1` says without the two sets**: for every state there is a pair of colours `P` such that 9 moves lead to
one of the 12 patterns with wing sign 1, or 7 moves lead to a column that is good for 9 turns, or the state itself is
good for 16 moves. -/
theorem sstm_stage1_iff : (∃ Z U, Columns9 Z ∧ Routes16 Z U ∧ Certificates16 U) ↔ ∀ c p, Balanced c →
    ∃ P, Reach1 (MovesOf IsSSTM) 9 (Target P) c p ∨
      Reach1 (MovesOf IsSSTM) 7 (fun c' p' => OnAxis c' P 2 ∧ Good (· ∈ T28s) 9 P c' p') c p ∨
      Good (MovesOf IsSSTM) 16 P c p := by
  constructor
  · rintro ⟨Z, U, hZ, hr, hU⟩ c p hc
    rcases hr c p hc with ⟨P, h | h⟩ | h
    · exact ⟨P, Or.inl h⟩
    · exact ⟨P, Or.inr (Or.inl (h.weaken fun _ _ g => ⟨g.1, hZ _ _ _ g.2⟩))⟩
    · obtain ⟨P, h⟩ := hU c p h; exact ⟨P, Or.inr (Or.inr h)⟩
  · intro h
    refine ⟨fun P c p => Good (· ∈ T28s) 9 P c p, fun c p => ∃ P, Good (MovesOf IsSSTM) 16 P c p,
      fun _ _ _ h => h, fun c p hc => ?_, fun _ _ h => h⟩
    obtain ⟨P, h | h | h⟩ := h c p hc
    exacts [Or.inl ⟨P, Or.inl h⟩, Or.inl ⟨P, Or.inr h⟩, Or.inr ⟨P, h⟩]

/-- **Every position of the 4x4x4 cube is solved in at most 51 single-slice turns: 16 + 15 + 20.** -/
theorem sstm_le_51 (s : State) (hs : Reachable s) : SolvableIn IsSSTM 51 s := by
  obtain ⟨g, hg, rfl⟩ := reachable_phys hs
  have s3 : ∀ q ∈ Phys, AtGoal2 q → SolvableIn IsSSTM (15 + 20) (act q start) := fun q hq h =>
    stage3_solves regrip_sstm (fun _ => IsFace.sstm) T20s_sub T20s_sstm sstm_stage3 cube3_diameter hq h
  obtain ⟨P, h | h | h⟩ := sstm_stage1_iff.1 sstm_stage1 _ (Perm.sign (g 1)) (colours_balanced g)
  · refine reach_solves regrip_sstm (fun _ => MovesOf.oneMove) hg h (k := 7 + (15 + 20)) fun q hq h => ?_
    have hp : Perm.sign (q 1) = 1 := h.2.2.2
    refine good_solves regrip_sstm (fun _ => MovesOf.oneMove) hq (P := P) ?_ s3
    rw [hp] at h ⊢; exact sstm_columns7 _ _ (colours_balanced q) h
  · exact reach_solves regrip_sstm (fun _ => MovesOf.oneMove) hg h (k := 9 + (15 + 20)) fun q hq h =>
      good_solves regrip_sstm T28s_sstm hq h.2 s3
  · exact good_solves regrip_sstm (fun _ => MovesOf.oneMove) hg h s3

/-! ## God's number -/

theorem godsNumber_le {ok n} (h : ∀ s, Reachable s → SolvableIn ok n s) : godsNumber ok ≤ n := Nat.sInf_le h
theorem le_godsNumber {ok n d} (h : ∀ s, Reachable s → SolvableIn ok n s)
    (hl : ∃ s, Reachable s ∧ ∀ sol : List Block, (∀ b ∈ sol, ok b) → Solved (applyAll sol s) → d ≤ sol.length) :
    d ≤ godsNumber ok := by
  obtain ⟨s, h1, h2⟩ := hl
  have hm : godsNumber ok ∈ {n | ∀ s, Reachable s → SolvableIn ok n s} := Nat.sInf_mem ⟨n, h⟩
  obtain ⟨sol, a, b, c⟩ := hm s h1
  exact (h2 sol a c).trans b

/-- God's number in the three metrics.  The lower bounds are those of `GodsNumber/Main.lean`. -/
theorem godsNumber_btm : 29 ≤ godsNumber IsBTM ∧ godsNumber IsBTM ≤ 49 := by
  refine ⟨le_godsNumber btm_le_49 ?_, godsNumber_le btm_le_49⟩
  obtain ⟨s, h1, h2⟩ := gods_number_btm
  exact ⟨s, h1, fun sol h => h2 sol fun b hb => (h b hb).1⟩
theorem godsNumber_obtm : 35 ≤ godsNumber IsOBTM ∧ godsNumber IsOBTM ≤ 54 := by
  refine ⟨le_godsNumber obtm_le_54 ?_, godsNumber_le obtm_le_54⟩
  obtain ⟨s, h1, h2⟩ := gods_number_obtm
  exact ⟨s, h1, fun sol h => h2 sol fun b hb => ⟨(h b hb).1, (h b hb).2.1⟩⟩
theorem godsNumber_sstm : 32 ≤ godsNumber IsSSTM ∧ godsNumber IsSSTM ≤ 51 := by
  refine ⟨le_godsNumber sstm_le_51 ?_, godsNumber_le sstm_le_51⟩
  obtain ⟨s, h1, h2⟩ := gods_number_sstm
  exact ⟨s, h1, fun sol h => h2 sol fun b hb => (h b hb).1⟩

end Cube4
