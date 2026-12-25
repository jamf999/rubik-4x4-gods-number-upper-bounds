import UpperBounds.Stages

/-! # Naming the wings, flipped edges, and the last sign

A permutation of the 24 wing places that commutes with `mate` moves whole edges.  It is a product of a flip (it
exchanges the two wings of some edges) and a permutation that keeps LOW and HIGH.  This is what makes the names of
the wings a free choice, up to a sign. -/
namespace Cube4
open Equiv

theorem mateFun_ne : ∀ i, mateFun i ≠ i := by decide +kernel
theorem low_mateFun : ∀ i, low (mateFun i) = !low i := by decide +kernel
theorem mate_apply (i) : mate i = mateFun i := rfl
theorem mate_mate' (i) : mate (mate i) = i := mate_mate i
theorem low_mate (i) : low (mate i) = !low i := low_mateFun i
theorem mate_mul_mate : mate * mate = 1 := by ext i; simp [mate_mate']
theorem mate_inv : mate⁻¹ = mate := by rw [inv_eq_iff_mul_eq_one, mate_mul_mate]
theorem sign_mate : Perm.sign mate = 1 := by decide +kernel

/-! ## Permutations that keep LOW and HIGH -/

/-- `φ` maps LOW places to LOW places and HIGH places to HIGH places -/
def LowPres (φ : Perm (Fin 24)) : Prop := ∀ i, low (φ i) = low i
instance : DecidablePred LowPres := fun φ => by unfold LowPres; infer_instance
theorem LowPres.one : LowPres 1 := fun _ => rfl
theorem LowPres.mul {φ ψ} (h : LowPres φ) (h' : LowPres ψ) : LowPres (φ * ψ) := fun i => (h _).trans (h' i)
theorem LowPres.inv {φ} (h : LowPres φ) : LowPres φ⁻¹ := fun i => by simpa using (h (φ⁻¹ i)).symm

theorem lowPart_aux (φ ψ : Perm (Fin 24)) (h : LowPres φ) (hi : ∀ i, ψ (φ i) = i) (i : Fin 24) :
    (if low (if low i then φ i else i) then ψ (if low i then φ i else i) else (if low i then φ i else i)) = i := by
  by_cases hl : low i = true
  · have e : (if low i = true then φ i else i) = φ i := ite_eq_left hl
    rw [e, hi]; exact ite_eq_left ((h i).trans hl)
  · have e : (if low i = true then φ i else i) = i := ite_eq_right hl
    rw [e]; exact ite_eq_right hl
/-- the part of `φ` on the LOW places; the identity on the HIGH places -/
def lowPart (φ : Perm (Fin 24)) : Perm (Fin 24) :=
  if h : LowPres φ then
    { toFun := fun i => if low i then φ i else i
      invFun := fun i => if low i then φ⁻¹ i else i
      left_inv := fun i => lowPart_aux φ φ⁻¹ h (fun j => φ.symm_apply_apply j) i
      right_inv := fun i => lowPart_aux φ⁻¹ φ h.inv (fun j => φ.apply_symm_apply j) i }
  else 1
theorem lowPart_apply {φ} (h : LowPres φ) (i) : lowPart φ i = if low i then φ i else i := by
  unfold lowPart; rw [dite_eq_left h]; rfl
theorem lowPart_mul {φ ψ} (h : LowPres φ) (h' : LowPres ψ) : lowPart (φ * ψ) = lowPart φ * lowPart ψ := by
  ext i
  rw [Perm.mul_apply, lowPart_apply (h.mul h'), lowPart_apply h', lowPart_apply h]
  by_cases hi : low i = true
  · simp [hi, h' i]
  · simp [hi]
theorem lowPart_one : lowPart 1 = 1 := by ext i; rw [lowPart_apply LowPres.one]; simp

/-- the sign of the permutation of the LOW places -/
def lowSign (φ : Perm (Fin 24)) : ℤˣ := Perm.sign (lowPart φ)
theorem lowSign_mul {φ ψ} (h : LowPres φ) (h' : LowPres ψ) : lowSign (φ * ψ) = lowSign φ * lowSign ψ := by
  unfold lowSign; rw [lowPart_mul h h', map_mul]
theorem lowSign_one : lowSign 1 = 1 := by unfold lowSign; rw [lowPart_one, map_one]
theorem lowSign_inv {φ} (h : LowPres φ) : lowSign φ⁻¹ = lowSign φ := by
  have := lowSign_mul h.inv h
  rw [inv_mul_cancel, lowSign_one] at this
  rw [eq_comm, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at this
  exact this

/-- whole edges moved without flips: an even permutation of the 24 wings -/
theorem sign_of_comm {α : Perm (Fin 24)} (h : LowPres α) (hc : ∀ i, α (mate i) = mate (α i)) :
    Perm.sign α = 1 := by
  have e : α = lowPart α * (mate * lowPart α * mate) := by
    ext i
    simp only [Perm.mul_apply]
    by_cases hi : low i = true
    · rw [lowPart_apply h (mate i), low_mate, hi]
      simp [mate_mate', lowPart_apply h, hi]
    · rw [lowPart_apply h (mate i), low_mate]
      have h2 : low (α i) = false := by rw [h i]; simpa using hi
      simp [hi, hc, mate_mate', lowPart_apply h, h2]
  rw [e]
  simp only [map_mul, sign_mate, one_mul, mul_one]
  exact Int.units_mul_self _

/-! ## Rotations of the whole cube -/

theorem whole_mate : ∀ b i, Cube4.whole b 1 1 (mate i) = mate (Cube4.whole b 1 1 i) := by decide +kernel
theorem whole_sign : ∀ b, Perm.sign (Cube4.whole b 1 1) = 1 := by decide +kernel
/-- a rotation of the whole cube moves whole edges, and it is even on the wings -/
theorem Rot.mate {ρ} (h : Rot ρ) : (∀ i, ρ 1 (mate i) = Cube4.mate (ρ 1 i)) ∧ Perm.sign (ρ 1) = 1 := by
  induction h with
  | one => exact ⟨fun _ => rfl, map_one _⟩
  | step b ρ _ ih =>
    refine ⟨fun i => ?_, ?_⟩
    · rw [Pi.mul_apply, Perm.mul_apply, Perm.mul_apply, ih.1, whole_mate]
    · rw [Pi.mul_apply, map_mul, ih.2, whole_sign, one_mul]

/-! ## Flips -/

/-- `ε` only exchanges the two wings of some edges -/
def Flip (ε : Perm (Fin 24)) : Prop := ∀ i, ε i = i ∨ ε i = mate i
theorem Flip.comm {ε} (h : Flip ε) (i) : ε (mate i) = mate (ε i) := by
  rcases h i with h1 | h1
  · rcases h (mate i) with h2 | h2
    · rw [h1, h2]
    · rw [mate_mate'] at h2
      exact absurd (ε.injective (h2.trans h1.symm)) (mateFun_ne i)
  · rcases h (mate i) with h2 | h2
    · exact absurd (ε.injective (h2.trans h1.symm)) (mateFun_ne i)
    · rw [h1, h2]
theorem Flip.mul_self {ε} (h : Flip ε) : ε * ε = 1 := by
  ext i
  rcases h i with h1 | h1
  · simp [h1]
  · simp [h1, h.comm, mate_mate']
theorem Flip.inv {ε} (h : Flip ε) : ε⁻¹ = ε := by rw [inv_eq_iff_mul_eq_one, h.mul_self]

/-- A permutation that commutes with `mate` becomes one that keeps LOW and HIGH after a flip. -/
theorem exists_flip {τ : Perm (Fin 24)} (hc : ∀ i, τ (mate i) = mate (τ i)) :
    ∃ ε, Flip ε ∧ LowPres (ε * τ) := by
  have hci : ∀ i, τ⁻¹ (mate i) = mate (τ⁻¹ i) := fun i => by
    rw [Perm.inv_eq_iff_eq, hc]; simp
  let f : Fin 24 → Fin 24 := fun i => if low (τ⁻¹ i) = low i then i else mate i
  have hf : ∀ i, f (f i) = i := fun i => by
    by_cases h : low (τ⁻¹ i) = low i
    · have : f i = i := ite_eq_left h
      rw [this, this]
    · have h2 : ¬low (τ⁻¹ (mate i)) = low (mate i) := by
        rw [hci, low_mate, low_mate]; intro e; exact h (Bool.not_inj e)
      have e1 : f i = mate i := ite_eq_right h
      have e2 : f (mate i) = mate (mate i) := ite_eq_right h2
      rw [e1, e2, mate_mate']
  have f1 : ∀ i, low (τ⁻¹ i) = low i → f i = i := fun i h => ite_eq_left h
  have f2 : ∀ i, ¬low (τ⁻¹ i) = low i → f i = mate i := fun i h => ite_eq_right h
  refine ⟨⟨f, f, hf, hf⟩, fun i => ?_, fun i => ?_⟩
  · show f i = i ∨ f i = mate i
    by_cases h : low (τ⁻¹ i) = low i
    · exact Or.inl (f1 i h)
    · exact Or.inr (f2 i h)
  · show low (f (τ i)) = low i
    have h0 : τ⁻¹ (τ i) = i := τ.symm_apply_apply i
    by_cases h : low (τ⁻¹ (τ i)) = low (τ i)
    · rw [f1 _ h, ← h, h0]
    · rw [f2 _ h, low_mate]
      rw [h0] at h
      revert h; cases low i <;> cases low (τ i) <;> simp

/-! ## The moves of merged stage 3 keep LOW and HIGH, and act on the last sign by `chi` -/

theorem T33_low : ∀ m ∈ T33, LowPres (m.gam 1) := by decide +kernel
theorem T33_chi : ∀ m ∈ T33, chi m = lowSign (m.gam 1) * Perm.sign (m.gam 0) := by decide +kernel
theorem T33_even : ∀ m ∈ T33, Perm.sign (m.gam 1) = 1 := by decide +kernel
theorem T20o_sub : ∀ m ∈ T20o, m ∈ T33 := by decide +kernel
theorem T20s_sub : ∀ m ∈ T20s, m ∈ T33 := by decide +kernel

theorem run33 {w : List Turn} (hw : ∀ m ∈ w, m ∈ T33) : LowPres (run w 1) ∧ Perm.sign (run w 1) = 1 ∧
    (w.map chi).prod = lowSign (run w 1) * Perm.sign (run w 0) := by
  induction w with
  | nil => exact ⟨LowPres.one, map_one _, by
      rw [List.map_nil, List.prod_nil]; show 1 = lowSign 1 * Perm.sign 1; rw [lowSign_one, map_one, one_mul]⟩
  | cons m w ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun x hx => hw x (by simp [hx])
    have hm := hw m (by simp)
    refine ⟨h1.mul (T33_low m hm), ?_, ?_⟩
    · rw [run, Pi.mul_apply, map_mul, h2, T33_even m hm, one_mul]
    · rw [List.map_cons, List.prod_cons, h3, T33_chi m hm, run, Pi.mul_apply, Pi.mul_apply,
        lowSign_mul h1 (T33_low m hm), map_mul]
      generalize lowSign (m.gam 1) = a
      generalize Perm.sign (m.gam 0) = b
      generalize lowSign (run w 1) = x
      generalize Perm.sign (run w 0) = y
      rw [mul_mul_mul_comm, mul_comm a x, mul_comm b y]

end Cube4
