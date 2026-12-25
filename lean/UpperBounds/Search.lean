/-! # Why the searches may take their short cuts

General facts about breadth-first search, for any set of states and moves.  The search programs use them; the main
theorems do not depend on this file.

* `within_symm`: a map that permutes the moves and keeps the goals keeps the distance, so one state per class is enough;
* `not_within_axes`: the states that are not reached within `n + 1` moves may be found axis by axis;
* `last_layer`: the set of states that are not reached yet shrinks by a rule that only looks at this set;
* `within_add`: the ball of radius `a + b` is found from the ball of radius `a` and all words of at most `b` moves;
* `within_project`: a path of abstract states lifts to a path of positions. -/
namespace Search
variable {S M : Type _} (mv : M → S → S) (T : M → Prop) (goal : S → Prop)

/-- at most `n` moves from `T` lead from `x` to a goal -/
inductive Within : Nat → S → Prop
  | goal {n x} : goal x → Within n x
  | step {n x} (m : M) : T m → Within n (mv m x) → Within (n + 1) x

variable {mv T goal}

theorem Within.mono {n k x} (h : Within mv T goal n x) (hk : n ≤ k) : Within mv T goal k x := by
  induction h generalizing k with
  | goal h => exact .goal h
  | step m hm _ ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact .step m hm (ih (by omega))
theorem within_zero {x} : Within mv T goal 0 x ↔ goal x := ⟨fun h => by cases h; assumption, .goal⟩
theorem within_succ {n x} : Within mv T goal (n + 1) x ↔ Within mv T goal n x ∨ ∃ m, T m ∧ Within mv T goal n (mv m x) := by
  constructor
  · intro h
    cases h with
    | goal h => exact Or.inl (.goal h)
    | step m hm h => exact Or.inr ⟨m, hm, h⟩
  · rintro (h | ⟨m, hm, h⟩)
    · exact h.mono (Nat.le_succ n)
    · exact .step m hm h

/-- **Symmetry reduction.**  Let `σ` map states to states and `τ` moves to moves, compatibly, and let `σ` map goals to
goals.  Then `σ` does not increase the distance to the goals. -/
theorem within_symm {σ : S → S} {τ : M → M} (hT : ∀ m, T m → T (τ m)) (hσ : ∀ m x, σ (mv m x) = mv (τ m) (σ x))
    (hg : ∀ x, goal x → goal (σ x)) {n x} (h : Within mv T goal n x) : Within mv T goal n (σ x) := by
  induction h with
  | goal h => exact .goal (hg _ h)
  | step m hm _ ih => exact .step (τ m) (hT m hm) (hσ m _ ▸ ih)
/-- if `σ` can be undone by a map of the same kind, distances are the same -/
theorem within_symm_iff {σ σ' : S → S} {τ τ' : M → M} (hT : ∀ m, T m → T (τ m)) (hT' : ∀ m, T m → T (τ' m))
    (hσ : ∀ m x, σ (mv m x) = mv (τ m) (σ x)) (hσ' : ∀ m x, σ' (mv m x) = mv (τ' m) (σ' x))
    (hg : ∀ x, goal x → goal (σ x)) (hg' : ∀ x, goal x → goal (σ' x)) (hi : ∀ x, σ' (σ x) = x) {n x} :
    Within mv T goal n (σ x) ↔ Within mv T goal n x :=
  ⟨fun h => hi x ▸ within_symm hT' hσ' hg' h, within_symm hT hσ hg⟩

/-- **Axis splitting.**  Let every move belong to one of the axes `A`.  A state is not within `n + 1` moves if and only
if, for every axis `a`, it is neither within `n` moves nor brought there by a move about `a`. -/
theorem not_within_axes {A : Type _} [Inhabited A] (ax : M → A) {n x} : ¬Within mv T goal (n + 1) x ↔
    ∀ a, ¬(Within mv T goal n x ∨ ∃ m, T m ∧ ax m = a ∧ Within mv T goal n (mv m x)) := by
  rw [within_succ]
  constructor
  · rintro h a (h1 | ⟨m, hm, -, h1⟩)
    · exact h (Or.inl h1)
    · exact h (Or.inr ⟨m, hm, h1⟩)
  · rintro h (h1 | ⟨m, hm, h1⟩)
    · exact h default (Or.inl h1)
    · exact h (ax m) (Or.inr ⟨m, hm, rfl, h1⟩)

/-- **The rule for the last layers.**  Let `U` be the states that are not within `n` moves.  A state is not within
`n + 1` moves if and only if it is in `U` and every move leaves it in `U`. -/
theorem last_layer {U : S → Prop} {n} (hU : ∀ x, U x ↔ ¬Within mv T goal n x) (x) :
    (U x ∧ ∀ m, T m → U (mv m x)) ↔ ¬Within mv T goal (n + 1) x := by
  rw [within_succ, not_or, hU]
  exact and_congr_right fun _ => ⟨fun h ⟨m, hm, h1⟩ => (hU _).1 (h m hm) h1, fun h m hm => (hU _).2 fun h1 => h ⟨m, hm, h1⟩⟩
/-- when nothing is left, everything is within `n` moves -/
theorem all_within {n} (h : ∀ x, ¬¬Within mv T goal n x) (x) : Within mv T goal n x := Classical.not_not.1 (h x)

/-- the state after the moves of a list, from left to right -/
def walk (mv : M → S → S) : List M → S → S
  | [], x => x
  | m :: w, x => walk mv w (mv m x)
/-- **Two balls.**  A state is within `a + b` moves if and only if some word of at most `b` moves brings it within `a`. -/
theorem within_add {a b x} : Within mv T goal (a + b) x ↔
    ∃ w : List M, (∀ m ∈ w, T m) ∧ w.length ≤ b ∧ Within mv T goal a (walk mv w x) := by
  induction b generalizing x with
  | zero =>
    constructor
    · exact fun h => ⟨[], by simp, Nat.le_refl 0, h⟩
    · rintro ⟨w, -, h2, h3⟩
      cases w with
      | nil => exact h3
      | cons m w => simp at h2
  | succ b ih =>
    rw [← Nat.add_assoc, within_succ]
    constructor
    · rintro (h | ⟨m, hm, h⟩)
      · obtain ⟨w, h1, h2, h3⟩ := ih.1 h
        exact ⟨w, h1, Nat.le_succ_of_le h2, h3⟩
      · obtain ⟨w, h1, h2, h3⟩ := ih.1 h
        exact ⟨m :: w, by simpa using ⟨hm, h1⟩, Nat.succ_le_succ h2, h3⟩
    · rintro ⟨w, h1, h2, h3⟩
      cases w with
      | nil => exact Or.inl (ih.2 ⟨[], by simp, Nat.zero_le _, h3⟩)
      | cons m w =>
        exact Or.inr ⟨m, h1 m (by simp), ih.2 ⟨w, fun x hx => h1 x (by simp [hx]), Nat.le_of_succ_le_succ h2, h3⟩⟩

/-- **Projection.**  Let `π` map positions to abstract states, compatibly with the moves.  If the abstract state of `x`
is within `n` moves of an abstract goal, then `x` is within `n` moves of a position whose abstract state is a goal. -/
theorem within_project {S' : Type _} {mv' : M → S' → S'} {goal' : S' → Prop} {π : S → S'}
    (h : ∀ m x, π (mv m x) = mv' m (π x)) {n x} (hx : Within mv' T goal' n (π x)) :
    Within mv T (fun y => goal' (π y)) n x := by
  generalize hy : π x = y at hx
  induction hx generalizing x with
  | goal h1 => subst hy; exact .goal h1
  | step m hm _ ih => subst hy; exact .step m hm (ih (h m x))

end Search
