import UpperBounds.Cube3

/-! # From stage to stage

The axioms speak about abstract states: colours of the centres, a pairing of the wing places, and signs.  This file
proves that every real position gives such states, and that real solutions follow:

* `Phys` holds for every position that turns can make;
* `goal2_ready`: a position at the goal of stage 2 is a start of merged stage 3 once the colours are renamed by a
  rotation (`exists_rename`) and the wings are named suitably;
* `ready_solves`: a position at the goal of merged stage 3 is a 3x3x3 cube (`legal_solves`, from `paired_is_face`).

The only axiom used here is `cube3_diameter`, and it enters as the hypothesis `Diam3`. -/
namespace Cube4
open Equiv

/-! ## What turns can do to corners and wings -/

theorem corner_lay : ∀ a i, lay a 0 i = 0 ∨ lay a 0 i = 3 := by decide +kernel
/-- a corner only notices the outer layers -/
theorem turn_corner (a v) : turn a v 0 =
    (turn a (fun l => if l = 0 then v 0 else 0) * turn a (fun l => if l = 3 then v 3 else 0)) 0 := by
  rw [← turn_add]; refine Equiv.ext fun i => ?_
  show (r a 0)^[(v (lay a 0 i)).val] i = (r a 0)^[((if lay a 0 i = 0 then v 0 else 0) +
    (if lay a 0 i = 3 then v 3 else 0) : Fin 4).val] i
  rcases corner_lay a i with h | h <;> rw [h] <;> simp
theorem faceElt_layer (a l t) (h : l = 0 ∨ l = 3) : FaceElt (turn a fun k => if k = l then t else 0) := by
  by_cases ht : t = 0
  · have : (fun k : Fin 4 => if k = l then t else 0) = 0 := by funext k; simp [ht]
    rw [this, turn_zero]; exact FaceElt.one
  · refine ⟨[⟨a, l, l, t⟩], fun b hb => ?_, ?_⟩
    · rw [List.mem_singleton.1 hb]; exact ⟨rfl, h, ht⟩
    · rw [blk, blk, one_mul, single]

/-- The two stickers of a wing stay together, and face turns can bring the corners where they are.
Every position that turns can make has this property. -/
def Phys : Subgroup Gam where
  carrier := {g | g 2 = g 1 ∧ ∃ f, FaceElt f ∧ f 0 = g 0}
  one_mem' := ⟨rfl, 1, FaceElt.one, rfl⟩
  mul_mem' := by
    rintro g h ⟨g2, f, hf, f0⟩ ⟨h2, f', hf', f0'⟩
    exact ⟨by rw [Pi.mul_apply, Pi.mul_apply, g2, h2], f * f', hf.mul hf', by rw [Pi.mul_apply, Pi.mul_apply, f0, f0']⟩
  inv_mem' := by
    rintro g ⟨g2, f, hf, f0⟩
    exact ⟨by rw [Pi.inv_apply, Pi.inv_apply, g2], f⁻¹, hf.inv, by rw [Pi.inv_apply, Pi.inv_apply, f0]⟩
theorem turn_phys (a v) : turn a v ∈ Phys :=
  ⟨turn_two a v, _, (faceElt_layer a 0 _ (Or.inl rfl)).mul (faceElt_layer a 3 _ (Or.inr rfl)), (turn_corner a v).symm⟩
theorem run_phys (w) : run w ∈ Phys := by
  induction w with
  | nil => exact Phys.one_mem
  | cons m w ih => exact Phys.mul_mem ih (turn_phys _ _)
theorem blk_phys (bs) : blk bs ∈ Phys := by
  induction bs with
  | nil => exact Phys.one_mem
  | cons b bs ih => exact Phys.mul_mem ih (turn_phys _ _)
theorem Rot.phys {ρ} (h : Rot ρ) : ρ ∈ Phys := by
  induction h with
  | one => exact Phys.one_mem
  | step b ρ _ ih => exact Phys.mul_mem (turn_phys _ _) ih
theorem reachable_phys {s} (h : Reachable s) : ∃ g ∈ Phys, s = act g start := by
  obtain ⟨bs, -, rfl⟩ := h
  exact ⟨blk bs, blk_phys bs, applyAll_blk bs start⟩

/-! ## Colours of the centres -/

theorem colours_mul (m g : Gam) : colours (m * g) = moveC m (colours g) := by
  funext i
  show face 3 ((m 3 * g 3)⁻¹ i) = face 3 ((g 3)⁻¹ ((m 3)⁻¹ i))
  rw [mul_inv_rev, Perm.mul_apply]
theorem face_card : ∀ k : Fin 6, (Finset.univ.filter fun i : Fin 24 => face 3 i = k).card = 4 := by decide +kernel
theorem colours_balanced (g : Gam) : Balanced (colours g) := fun k => by
  rw [← face_card k]
  refine Finset.card_bij (fun i _ => (g 3)⁻¹ i) (fun i hi => ?_) (fun i _ j _ e => (g 3)⁻¹.injective e) fun j hj => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
  · refine ⟨g 3 j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, (g 3).symm_apply_apply j⟩
    show face 3 ((g 3)⁻¹ (g 3 j)) = k
    rw [show (g 3)⁻¹ (g 3 j) = j from (g 3).symm_apply_apply j]; exact (Finset.mem_filter.1 hj).2

/-- a rotation made of quarter turns of the whole cube, and how it renames the colours -/
def rotOf : List (Fin 3) → Gam
  | [] => 1
  | b :: l => Cube4.whole b 1 * rotOf l
def nameOf : List (Fin 3) → Fin 6 → Fin 6
  | [], x => x
  | b :: l, x => nameOf l (faceTurn b x)
theorem rotOf_rot (l) : Rot (rotOf l) := by
  induction l with
  | nil => exact Rot.one
  | cons b l ih => exact Rot.step _ _ ih
theorem rotOf_name (l) (c i) : face c ((rotOf l c)⁻¹ i) = nameOf l (face c i) := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih =>
    have hi : (Cube4.whole b 1 c)⁻¹ i = r b c (r b c (r b c i)) := by
      have : (Cube4.whole b 1)⁻¹ = turn b (-fun _ => 1) := (turn_neg _ _).symm
      rw [← Pi.inv_apply, this]; rfl
    rw [rotOf, Pi.mul_apply, mul_inv_rev, Perm.mul_apply, ih, hi, face_whole]; rfl
theorem nameOf_inj (l) (x y) (h : nameOf l x = nameOf l y) : x = y := by
  induction l generalizing x y with
  | nil => exact h
  | cons b l ih => exact faceTurn_inj b _ _ (ih _ _ h)
theorem colours_rename (g l) : colours (g * rotOf l) = fun i => nameOf l (colours g i) := by
  funext i
  show face 3 ((g 3 * rotOf l 3)⁻¹ i) = nameOf l (face 3 ((g 3)⁻¹ i))
  rw [mul_inv_rev, Perm.mul_apply, rotOf_name]

/-- the pairs of opposite faces can be permuted at will by rotations -/
theorem name_axes : ∀ x0 x1 x2 : Fin 3, x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
    ∃ l ∈ [[], [0], [1], [2], [0, 1], [1, 0]], ∀ x, axisOf (nameOf l x) = ![x0, x1, x2] (axisOf x) := by decide +kernel
theorem axis_place : ∀ X : Fin 3, ∃ i, axisOf (face 3 i) = X := by decide +kernel
theorem axis_two : ∀ x : Fin 6, axisOf x = 2 → x = 4 ∨ x = 5 := by decide +kernel
theorem axis_first : ∀ P, axisOf (first P) = P := by decide
theorem bool_not : ∀ v ε : Bool, ¬v = ε ↔ v = !ε := by decide

/-- If every pair of opposite colours is on an axis, a renaming of the colours by a rotation brings every pair to its
own axis.  If the pair `P` was on the axis B-F in one of the 12 patterns, the pair B, F is now in one of them. -/
theorem exists_rename {c : Colours} {P : Fin 3} (h2 : OnAxis c P 2) (hX : ∀ Q, ∃ X, OnAxis c Q X) (hP : InP12 c P) :
    ∃ l, (∀ Q, OnAxis (fun i => nameOf l (c i)) Q Q) ∧ InP12 (fun i => nameOf l (c i)) 2 := by
  choose X hX using hX
  have inj : ∀ Q Q', X Q = X Q' → Q = Q' := fun Q Q' e => by
    obtain ⟨i, hi⟩ := axis_place (X Q)
    exact ((hX Q i).2 hi).symm.trans ((hX Q' i).2 (hi.trans e))
  have XP : X P = 2 := by
    obtain ⟨i, hi⟩ := axis_place (X P)
    exact hi.symm.trans ((h2 i).1 ((hX P i).2 hi))
  obtain ⟨l, -, hl⟩ := name_axes (X 0) (X 1) (X 2) (fun e => absurd (inj _ _ e) (by decide))
    (fun e => absurd (inj _ _ e) (by decide)) (fun e => absurd (inj _ _ e) (by decide))
  have hl' : ∀ x, axisOf (nameOf l x) = X (axisOf x) := fun x => by
    rw [hl]; generalize axisOf x = q; revert q; intro q; fin_cases q <;> rfl
  have key : ∀ i, axisOf (nameOf l (c i)) = axisOf (face 3 i) := fun i => by
    rw [hl']; exact ((hX _ i).1 rfl).symm
  refine ⟨l, fun Q i => by rw [key], ?_⟩
  obtain ⟨α, β, γ, ε, n0, n1, hv⟩ := hP
  have cP : ∀ i, axisOf (face 3 i) = 2 → axisOf (c i) = P := fun i hi => (h2 i).2 hi
  have f2 : first 2 = 4 := by decide
  rcases axis_two (nameOf l (first P)) (by rw [hl', axis_first, XP]) with e | e
  · refine ⟨α, β, γ, ε, n0, n1, fun i hi => ?_⟩
    show nameOf l (c i) = first 2 ↔ _
    rw [← hv i hi, f2, ← e]
    exact ⟨fun h => nameOf_inj l _ _ h, fun h => by rw [h]⟩
  · refine ⟨α, β, γ, !ε, n0, n1, fun i hi => ?_⟩
    have h1 : nameOf l (c i) = first 2 ↔ ¬c i = first P := by
      rw [f2]
      constructor
      · intro h h'; rw [h', e] at h; exact absurd h (by decide)
      · intro h
        rcases axis_two (nameOf l (c i)) (by rw [key, hi]) with h' | h'
        · exact h'
        · exact absurd (nameOf_inj l _ _ (h'.trans e.symm)) h
    show nameOf l (c i) = first 2 ↔ _
    rw [h1, hv i hi]; exact bool_not _ _

/-! ## The goal of stage 2, and merged stage 3 -/

/-- the pairing of the wing places that belongs to a position -/
def pairing (g : Gam) : Perm (Fin 24) := g 1 * mate * (g 1)⁻¹
theorem pairing_ok (g) : Pairing (pairing g) := by
  constructor
  · intro i
    have : pairing g * pairing g = 1 := by
      have : pairing g * pairing g = g 1 * (mate * mate) * (g 1)⁻¹ := by unfold pairing; group
      rw [this, mate_mul_mate]; group
    exact congrFun (congrArg DFunLike.coe this) i
  · intro i h
    have h1 : g 1 (mate ((g 1)⁻¹ i)) = i := h
    exact mateFun_ne ((g 1)⁻¹ i) ((Perm.eq_inv_iff_eq).2 h1)
theorem pairing_mul (m g : Gam) : pairing (m * g) = m 1 * pairing g * (m 1)⁻¹ := by
  unfold pairing; rw [Pi.mul_apply]; group
theorem comm_of_conj {φ τ : Perm (Fin 24)} (h : φ * mate * φ⁻¹ = (φ * τ) * mate * (φ * τ)⁻¹) (i) :
    τ (mate i) = mate (τ i) := by
  have h1 : mate * τ = τ * mate := by
    have : φ * (mate * τ) = φ * (τ * mate) := by
      calc φ * (mate * τ) = (φ * mate * φ⁻¹) * (φ * τ) := by group
        _ = φ * (τ * mate) := by rw [h]; group
    exact mul_left_cancel this
  exact (congrFun (congrArg DFunLike.coe h1) i).symm

/-- the position `g` is at the goal of stage 2, for some legal naming of its wings -/
def AtGoal2 (g : Gam) : Prop :=
  ∃ P φ, φ * mate * φ⁻¹ = pairing g ∧ Perm.sign φ = Perm.sign (g 1) ∧ Goal2 P φ (colours g)

/-- the 3x3x3 theorem, as a hypothesis (it is the axiom `cube3_diameter`) -/
def Diam3 (n : ℕ) : Prop := ∀ fs : List Block, (∀ b ∈ fs, IsFace b) → SolvableIn IsFace n (applyAll fs start)

theorem half_legal : ∀ a, LowPres (Cube4.whole a 2 1) ∧ (∀ i, Cube4.whole a 2 1 (mate i) = mate (Cube4.whole a 2 1 i)) ∧
    lowSign (Cube4.whole a 2 1) = Perm.sign (Cube4.whole a 2 0) := by decide +kernel

/-- **Stage 4.**  A position at the goal of merged stage 3 is solved like a 3x3x3 cube. -/
theorem legal_solves {ok : Block → Prop} (hok : Regrip ok) (hf : ∀ b, IsFace b → ok b) {n} (h3 : Diam3 n) {g}
    (hg : g ∈ Phys) (hl : Legal g) (hc : colours g = face 3 ∨ ∃ a, colours g = moveC (whole a 2) (face 3)) :
    SolvableIn ok n (act g start) := by
  have main : ∀ h ∈ Phys, Legal h → colours h = face 3 → SolvableIn ok n (act h start) := fun h hh hl hc => by
    obtain ⟨fs, h1, h2⟩ := paired_is_face hh.1 hh.2 hc hl
    rw [h2]; exact (h3 fs h1).weaken hf
  rcases hc with hc | ⟨a, hc⟩
  · exact main g hg hl hc
  · have hw : Cube4.whole a (-2) * Cube4.whole a 2 = 1 := by rw [← whole_inv, inv_mul_cancel]
    refine solvable_rot hok (Rot.whole a (-2)) ?_
    rw [← act_mul]
    refine main _ (Phys.mul_mem (Rot.whole a (-2)).phys hg) (Legal.mul ?_ hl) ?_
    · have : (-2 : Fin 4) = 2 := by decide
      obtain ⟨h1, h2, h3⟩ := half_legal a
      rw [this]
      exact ⟨_, 1, (mul_one _).symm, h1, h2, Flip.one, map_one _, h3⟩
    · rw [colours_mul, hc]
      funext i
      show face 3 ((Cube4.whole a 2 3)⁻¹ ((Cube4.whole a (-2) 3)⁻¹ i)) = face 3 i
      rw [← Perm.mul_apply, ← mul_inv_rev, ← Pi.mul_apply, hw]; rfl

/-- **`q` is ready for merged stage 3, which needs at most `n` turns from it.**  The colours of the position `q` are
renamed by a rotation `rotOf l`, some edges `ε` are flipped so that the names of the wings agree with LOW and HIGH, and the
state that merged stage 3 then sees has a solution of at most `n` turns. -/
def Ready (T : Turn → Prop) (n : ℕ) (q : Gam) : Prop :=
  ∃ l ε, Flip ε ∧ Perm.sign ε = 1 ∧ LowPres ((q * rotOf l) 1 * ε) ∧
    Near3 T n (pairing q) (colours (q * rotOf l)) (lowSign ((q * rotOf l) 1 * ε) * Perm.sign ((q * rotOf l) 0))

theorem pairing_rotOf (g l) : pairing (g * rotOf l) = pairing g := by
  have : rotOf l 1 * mate * (rotOf l 1)⁻¹ = mate := by
    rw [mul_inv_eq_iff_eq_mul]; exact Equiv.ext fun i => (rotOf_rot l).mate.1 i
  calc pairing (g * rotOf l) = g 1 * (rotOf l 1 * mate * (rotOf l 1)⁻¹) * (g 1)⁻¹ := by
        unfold pairing; rw [Pi.mul_apply]; group
    _ = pairing g := by rw [this]; rfl
theorem pairing_flip (g : Gam) {ε} (h : Flip ε) : (g 1 * ε) * mate * (g 1 * ε)⁻¹ = pairing g := by
  have : ε * mate * ε⁻¹ = mate := by rw [mul_inv_eq_iff_eq_mul]; exact Equiv.ext fun i => h.comm i
  calc (g 1 * ε) * mate * (g 1 * ε)⁻¹ = g 1 * (ε * mate * ε⁻¹) * (g 1)⁻¹ := by group
    _ = pairing g := by rw [this]; rfl

/-- **The hand-off from stage 2 to stage 3.**  Every position at the goal of stage 2 is a start of merged stage 3. -/
theorem goal2_ready {T : Turn → Prop} {n} (h3 : Stage3 T n) {g} (h : AtGoal2 g) : Ready T n g := by
  obtain ⟨P, φ, hφ, hs, hlow, hc2, hcX, hcP, hs1⟩ := h
  -- the colours are renamed, so that every pair of opposite colours is on its own axis
  obtain ⟨l, hon, hin⟩ := exists_rename hc2 hcX hcP
  have hr := (rotOf_rot l).mate
  -- the wings called low are on the LOW places
  obtain ⟨ψ, hψ, hψs, hψl⟩ : ∃ ψ : Perm (Fin 24), ψ * mate * ψ⁻¹ = pairing g ∧ Perm.sign ψ = 1 ∧ LowPres ψ := by
    rcases hlow with hlow | hlow
    · exact ⟨φ, hφ, hs1, hlow⟩
    · refine ⟨φ * mate, ?_, by rw [map_mul, hs1, sign_mate, one_mul], fun i => ?_⟩
      · rw [← hφ]; group
      · rw [Perm.mul_apply, hlow, low_mate, Bool.not_not]
  have hp' := pairing_rotOf g l
  have hs' : Perm.sign ((g * rotOf l) 1) = 1 := by rw [Pi.mul_apply, map_mul, hr.2, mul_one, ← hs, hs1]
  have hcol := colours_rename g l
  rw [← hcol] at hon hin
  -- flipping some edges makes the names of the wings agree with LOW and HIGH
  refine ⟨l, ?_⟩
  rw [← hp'] at hψ ⊢
  generalize g * rotOf l = q at hs' hψ hon hin ⊢
  have hcomm : ∀ i, (ψ⁻¹ * q 1) (mate i) = mate ((ψ⁻¹ * q 1) i) := by
    refine comm_of_conj (φ := ψ) ?_
    rw [hψ, mul_inv_cancel_left]; rfl
  obtain ⟨ε, hε, hεl⟩ := exists_flip (τ := (ψ⁻¹ * q 1)⁻¹) (comm_inv hcomm)
  have hτ : LowPres (ψ⁻¹ * q 1 * ε) := by
    have := hεl.inv; rwa [mul_inv_rev, inv_inv, hε.inv] at this
  have hτc : ∀ i, (ψ⁻¹ * q 1 * ε) (mate i) = mate ((ψ⁻¹ * q 1 * ε) i) := fun i => by
    rw [Perm.mul_apply, hε.comm, hcomm]; rfl
  have hα : LowPres (q 1 * ε) := by
    have := hψl.mul hτ; rwa [← mul_assoc, mul_inv_cancel_left] at this
  have hαs : Perm.sign (q 1 * ε) = 1 := by
    have e : q 1 * ε = ψ * (ψ⁻¹ * q 1 * ε) := by group
    rw [e, map_mul, hψs, sign_of_comm hτ hτc, one_mul]
  have hεs : Perm.sign ε = 1 := by rwa [map_mul, hs', one_mul] at hαs
  exact ⟨ε, hε, hεs, hα, h3 _ _ _ ⟨⟨q 1 * ε, hα, hαs, (pairing_flip q hε).symm⟩, colours_balanced q, hon, hin⟩⟩

/-- **Stages 3 and 4.**  A position that is ready for merged stage 3 within `n` turns is solved in `n + k` moves, where
`k` is the 3x3x3 bound.  The turns `T` have to be moves `ok` up to a rotation. -/
theorem ready_solves {ok : Block → Prop} (hok : Regrip ok) (hf : ∀ b, IsFace b → ok b) {T : Turn → Prop}
    (hT : ∀ m, T m → m ∈ T33) (hT' : ∀ m, T m → OneMove ok m) {n k} (h4 : Diam3 k) {g}
    (hg : g ∈ Phys) (h : Ready T n g) : SolvableIn ok (n + k) (act g start) := by
  obtain ⟨l, ε, hε, hεs, hα, w, hw, hM, hb, hc⟩ := h
  refine solvable_rename (rotOf_rot l) ?_
  have hg' := Phys.mul_mem hg (rotOf_rot l).phys
  rw [← pairing_rotOf g l] at hM
  generalize g * rotOf l = q at hg' hα hM hb hc ⊢
  have hαp := pairing_flip q hε
  refine (solvable_run hok w (fun m hm => hT' m (hw.1 m hm)) (n := k) ?_).mono (Nat.add_le_add_right hw.2 k)
  rw [← act_mul]
  obtain ⟨w1, w2, w3⟩ := run33 fun m hm => hT m (hw.1 m hm)
  refine legal_solves hok hf h4 (Phys.mul_mem (run_phys w) hg') ?_ (by rwa [colours_mul])
  refine ⟨run w 1 * (q 1 * ε), ε, ?_, w1.mul hα, fun i => ?_, hε, hεs, ?_⟩
  · rw [Pi.mul_apply, mul_assoc, mul_assoc, hε.mul_self, mul_one]
  · have h1 : (run w 1 * (q 1 * ε)) * mate * (run w 1 * (q 1 * ε))⁻¹ = mate := by
      calc _ = run w 1 * ((q 1 * ε) * mate * (q 1 * ε)⁻¹) * (run w 1)⁻¹ := by group
        _ = mate := by rw [hαp, hM]
    rw [mul_inv_eq_iff_eq_mul] at h1
    exact congrFun (congrArg DFunLike.coe h1) i
  · rw [w3] at hb
    rw [lowSign_mul w1 hα, Pi.mul_apply, map_mul]
    generalize lowSign (run w 1) = a at hb ⊢
    generalize Perm.sign (run w 0) = b at hb ⊢
    generalize lowSign (q 1 * ε) = x at hb ⊢
    generalize Perm.sign (q 0) = y at hb ⊢
    rw [mul_mul_mul_comm] at hb
    rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at hb
    exact hb

/-- **From the goal of stage 2 to the solved cube.**  Let merged stage 3 need at most `n` of the turns `T`, each of which
is one of the moves `ok` up to a rotation.  Then every position at the goal of stage 2 is solved in `n + k` moves. -/
theorem stage3_solves {ok : Block → Prop} (hok : Regrip ok) (hf : ∀ b, IsFace b → ok b) {T : Turn → Prop}
    (hT : ∀ m, T m → m ∈ T33) (hT' : ∀ m, T m → OneMove ok m) {n k} (h3 : Stage3 T n) (h4 : Diam3 k) {g}
    (hg : g ∈ Phys) (h : AtGoal2 g) : SolvableIn ok (n + k) (act g start) :=
  ready_solves hok hf hT hT' h4 hg (goal2_ready h3 h)

end Cube4
