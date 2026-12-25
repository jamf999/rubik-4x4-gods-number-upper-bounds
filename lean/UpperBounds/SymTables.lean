import UpperBounds.Tables
import UpperBounds.Wings

/-! # The 48 symmetries of the cube: finite checks

The maps are those of `up4.h` (`up4_sym`), in the numbers of the model.  `UpperBounds/Symmetry.lean` uses these facts. -/
namespace Cube4
open Equiv

def symFun (T : ℕ) (s : Fin 48) (i : Fin 24) : Fin 24 :=
  ⟨(T >>> (5 * (24 * s.val + i.val))) % 32 % 24, Nat.mod_lt _ (by decide)⟩
def symAxis (s : Fin 48) (a : Fin 3) : Fin 3 := ⟨(symAx >>> (2 * (3 * s.val + a.val))) % 4 % 3, Nat.mod_lt _ (by decide)⟩
def symRev (s : Fin 48) (a : Fin 3) : Bool := symRv.testBit (3 * s.val + a.val)
def symNeg (s : Fin 48) (a : Fin 3) : Bool := symNg.testBit (3 * s.val + a.val)
/-- these are the symmetries of `up4.h` -/
theorem up4_sym : ∀ s : Fin 48, ∀ i : Fin 24, symFun symWT s (toW i) = toW (upEntry upSWT s i) ∧
    symFun symXT s (toC i) = toC (upEntry upSXT s i) := by decide +kernel
theorem symFun_inj : ∀ s : Fin 48, (∀ i j, symFun symWT s i = symFun symWT s j → i = j) ∧
    ∀ i j, symFun symXT s i = symFun symXT s j → i = j := by decide +kernel
/-- a turn vector with the layers in reverse order (`f`) and the angles reversed (`n`) -/
def refl (f n : Bool) (v : Fin 4 → Fin 4) : Fin 4 → Fin 4 := fun l =>
  if n then -v (if f then Fin.rev l else l) else v (if f then Fin.rev l else l)
/-- the turn that one sees after the symmetry `s` -/
def symTurn (s : Fin 48) (m : Turn) : Turn := (symAxis s m.1, refl (symRev s m.1) (symNeg s m.1) m.2)

/-- a symmetry maps layers to layers, and quarter turns to quarter turns -/
theorem sym_table : ∀ s : Fin 48, ∀ a : Fin 3, ∀ i : Fin 24,
    (lay (symAxis s a) 1 (symFun symWT s i) = if symRev s a then Fin.rev (lay a 1 i) else lay a 1 i) ∧
    (lay (symAxis s a) 3 (symFun symXT s i) = if symRev s a then Fin.rev (lay a 3 i) else lay a 3 i) ∧
    ∀ t : Fin 4, symFun symWT s ((r a 1)^[t.val] i) =
        (r (symAxis s a) 1)^[(if symNeg s a then -t else t).val] (symFun symWT s i) ∧
      symFun symXT s ((r a 3)^[t.val] i) =
        (r (symAxis s a) 3)^[(if symNeg s a then -t else t).val] (symFun symXT s i) := by decide +kernel
theorem refl_block : ∀ f n : Bool, ∀ lo hi t l : Fin 4,
    (if n then -(if lo ≤ (if f then Fin.rev l else l) ∧ (if f then Fin.rev l else l) ≤ hi then t else 0)
      else (if lo ≤ (if f then Fin.rev l else l) ∧ (if f then Fin.rev l else l) ≤ hi then t else 0)) =
    if (if f then Fin.rev hi else lo) ≤ l ∧ l ≤ (if f then Fin.rev lo else hi) then (if n then -t else t) else 0 := by
  decide
theorem refl_ok : ∀ f n : Bool, ∀ lo hi t : Fin 4,
    ((lo ≤ hi ∧ ¬(lo = 0 ∧ hi = 3) ∧ t ≠ 0) → ((if f then Fin.rev hi else lo) ≤ (if f then Fin.rev lo else hi) ∧
      ¬((if f then Fin.rev hi else lo) = 0 ∧ (if f then Fin.rev lo else hi) = 3) ∧ (if n then -t else t) ≠ 0)) ∧
    ((lo = hi ∧ t ≠ 0) → ((if f then Fin.rev hi else lo) = (if f then Fin.rev lo else hi) ∧ (if n then -t else t) ≠ 0)) ∧
    ((lo = 0 ∨ hi = 3) → ((if f then Fin.rev hi else lo) = 0 ∨ (if f then Fin.rev lo else hi) = 3)) := by decide
/-- the 16 symmetries that keep the axis B-F -/
def Keeps (s : Fin 48) : Prop := symAxis s 2 = 2
instance : DecidablePred Keeps := fun s => by unfold Keeps; infer_instance
theorem keeps_card : (Finset.univ.filter Keeps).card = 16 := by decide +kernel
theorem symTurn_T33 : ∀ s, Keeps s → ∀ m ∈ T33, symTurn s m ∈ T33 := by decide +kernel
theorem symTurn_T20o : ∀ s, Keeps s → ∀ m ∈ T20o, symTurn s m ∈ T20o := by decide +kernel
theorem symTurn_T20s : ∀ s, Keeps s → ∀ m ∈ T20s, symTurn s m ∈ T20s := by decide +kernel
theorem symTurn_T47 : ∀ s, Keeps s → ∀ m ∈ T47, symTurn s m ∈ T47 := by decide +kernel
theorem symTurn_T28s : ∀ s, Keeps s → ∀ m ∈ T28s, symTurn s m ∈ T28s := by decide +kernel

theorem sym_mate : ∀ s : Fin 48, ∀ i : Fin 24, symFun symWT s (mate i) = mate (symFun symWT s i) := by decide +kernel
theorem sym_low : ∀ s, Keeps s → (∀ i, low (symFun symWT s i) = low i) ∨ ∀ i, low (symFun symWT s i) = !low i := by
  decide +kernel
theorem sym_face : ∀ s, ∀ i, axisOf (face 3 (symFun symXT s i)) = symAxis s (axisOf (face 3 i)) := by decide +kernel
theorem sym_pattern : ∀ s, Keeps s → ∀ α β γ ε : Bool, (α, β, γ) ≠ (false, false, false) → (α, β, γ) ≠ (true, true, true) →
    ∃ α' β' γ' ε' : Bool, (α', β', γ') ≠ (false, false, false) ∧ (α', β', γ') ≠ (true, true, true) ∧
      ∀ i, axisOf (face 3 i) = 2 → inPattern α' β' γ' ε' (symFun symXT s i) = inPattern α β γ ε i := by decide +kernel
theorem symAxis_inj : ∀ s a b, symAxis s a = symAxis s b → a = b := by decide +kernel

/-- every one of the 48 symmetries becomes one of the 16 after a rotation `R` of the cube -/
def regripTo (k : Fin 3) : Gam := if k = 0 then 1 else whole (Fin.ofNat 3 (k.val - 1)) 1
theorem sym_regrip : ∀ s : Fin 48, ∃ k, ∃ s', Keeps s' ∧ ∀ i, regripTo k 3 (symFun symXT s i) = symFun symXT s' i := by
  decide +kernel

/-! ## Merged stage 3: a symmetry and a change of the colours -/

/-- the change of the colours that goes with the symmetry `s`: the pair on the axis `a` becomes the pair on the axis
`symAxis s a`, and `e a` tells whether its two colours are exchanged -/
def symCol (s : Fin 48) (e : Fin 3 → Bool) (x : Fin 6) : Fin 6 :=
  ⟨(2 * (symAxis s (axisOf x)).val + if e (axisOf x) then 1 - x.val % 2 else x.val % 2) % 6, Nat.mod_lt _ (by decide)⟩
/-- the four goals of merged stage 3, for the centres -/
def goalC (k : Fin 4) (i : Fin 24) : Fin 6 :=
  face 3 (if k = 0 then i else (r (Fin.ofNat 3 (k.val - 1)) 3)^[2] i)
/-- the pairs of a symmetry that keeps the axis B-F and a change of the colours that keep the set of the four goals -/
def Keeps3 (s : Fin 48) (e : Fin 3 → Bool) : Prop :=
  Keeps s ∧ ∀ k, ∃ k', ∀ i, symCol s e (goalC k i) = goalC k' (symFun symXT s i)
instance (s e) : Decidable (Keeps3 s e) := by unfold Keeps3; infer_instance
/-- there are 64 of them -/
theorem keeps3_card : (Finset.univ.filter fun x : Fin 48 × (Fin 3 → Bool) => Keeps3 x.1 x.2).card = 64 := by decide +kernel
/-- for a symmetry that keeps the axis B-F, the goals are kept if the number of exchanged pairs has the right parity -/
theorem keeps3_parity : ∀ s, Keeps s → ∃ δ : Bool, ∀ e : Fin 3 → Bool, Keeps3 s e ↔ (e 0 ^^ e 1 ^^ e 2) = δ := by
  decide +kernel
theorem goalC_spec : ∀ i : Fin 24, goalC 0 i = face 3 i ∧ ∀ a : Fin 3, goalC a.succ i = face 3 ((whole a 2 3)⁻¹ i) := by
  have h : ∀ a : Fin 3, (whole a 2 3)⁻¹ = whole a 2 3 := fun a => by rw [← Pi.inv_apply, whole_inv]; rfl
  have k : ∀ i : Fin 24, goalC 0 i = face 3 i ∧ ∀ a : Fin 3, goalC a.succ i = face 3 (whole a 2 3 i) := by decide +kernel
  exact fun i => ⟨(k i).1, fun a => by rw [h]; exact (k i).2 a⟩
theorem symCol_axis : ∀ s, ∀ e : Fin 3 → Bool, ∀ x, axisOf (symCol s e x) = symAxis s (axisOf x) := by decide +kernel
theorem symCol_inj : ∀ s, ∀ e : Fin 3 → Bool, ∀ x y, symCol s e x = symCol s e y → x = y := by decide +kernel
theorem sym_chi : ∀ s, Keeps s → ∀ m ∈ T33, chi (symTurn s m) = chi m := by decide +kernel
theorem two_colours : ∀ x : Fin 6, ∀ P, axisOf x = P → x = first P ∨ x = ⟨2 * P.val + 1, by omega⟩ := by decide
theorem axisOf_first : ∀ P, axisOf (first P) = P := by decide

end Cube4
