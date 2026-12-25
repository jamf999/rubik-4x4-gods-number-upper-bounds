import UpperBounds.SymTables

/-! # The symmetry reductions of the searches

The search programs keep one state per class under a group of symmetries.  This file proves that the notions the
axioms speak about do not depend on the choice of the state in its class:

* `Reach1.sym`: stage 1, for all 48 symmetries of the cube (rotations and reflections);
* `Good.sym`, `Good.recolour`, `Good.column`: stage 2, for the 16 symmetries that keep the axis B-F, for changes of
  the colours, and for everything about the centres that a column does not record;
* `Near3.sym`: merged stage 3, for 64 pairs of a symmetry and a change of the colours.

The main theorems do not need this file: the axioms are statements about all states. -/
namespace Cube4
open Equiv

/-! ## The 48 symmetries -/

/-- the symmetry `s`, as a permutation of the wing places, and of the centre places -/
noncomputable def SW (s : Fin 48) : Perm (Fin 24) := Equiv.ofBijective (symFun symWT s)
  (Finite.injective_iff_bijective.1 fun i j => (symFun_inj s).1 i j)
noncomputable def SX (s : Fin 48) : Perm (Fin 24) := Equiv.ofBijective (symFun symXT s)
  (Finite.injective_iff_bijective.1 fun i j => (symFun_inj s).2 i j)
theorem SW_apply (s i) : SW s i = symFun symWT s i := rfl
theorem SX_apply (s i) : SX s i = symFun symXT s i := rfl

theorem refl_layer (f n : Bool) (v : Fin 4 → Fin 4) (l : Fin 4) :
    refl f n v (if f then Fin.rev l else l) = if n then -v l else v l := by
  unfold refl; cases f <;> simp
theorem sym_turn (s : Fin 48) (m : Turn) :
    SW s * m.gam 1 = (symTurn s m).gam 1 * SW s ∧ SX s * m.gam 3 = (symTurn s m).gam 3 * SX s := by
  obtain ⟨a, v⟩ := m
  constructor <;> refine Equiv.ext fun i => ?_ <;> obtain ⟨h1, h2, h3⟩ := sym_table s a i
  · have := (h3 (v (lay a 1 i))).1
    show symFun symWT s ((r a 1)^[(v (lay a 1 i)).val] i) = (r (symAxis s a) 1)^[
      (refl (symRev s a) (symNeg s a) v (lay (symAxis s a) 1 (symFun symWT s i))).val] (symFun symWT s i)
    rw [this, h1, refl_layer]
  · have := (h3 (v (lay a 3 i))).2
    show symFun symXT s ((r a 3)^[(v (lay a 3 i)).val] i) = (r (symAxis s a) 3)^[
      (refl (symRev s a) (symNeg s a) v (lay (symAxis s a) 3 (symFun symXT s i))).val] (symFun symXT s i)
    rw [this, h2, refl_layer]

/-- `g'` is what one sees of `g` after the symmetry `s` -/
def Seen (s : Fin 48) (g g' : Gam) : Prop := SW s * g 1 = g' 1 * SW s ∧ SX s * g 3 = g' 3 * SX s
theorem Seen.mul {s g g' h h'} (a : Seen s g g') (b : Seen s h h') : Seen s (g * h) (g' * h') := by
  constructor
  · rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, a.1, mul_assoc, b.1, mul_assoc]
  · rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, a.2, mul_assoc, b.2, mul_assoc]
theorem Seen.one (s) : Seen s 1 1 := ⟨by simp, by simp⟩
theorem seen_run (s) (w : List Turn) : Seen s (run w) (run (w.map (symTurn s))) := by
  induction w with
  | nil => exact Seen.one s
  | cons m w ih => exact ih.mul (sym_turn s m)
theorem refl_const (f n : Bool) : refl f n (fun _ => 1) = fun _ => if n then -1 else 1 := by unfold refl; cases n <;> rfl
theorem seen_rot (s) {ρ} (h : Rot ρ) : ∃ ρ', Rot ρ' ∧ Seen s ρ ρ' := by
  induction h with
  | one => exact ⟨1, Rot.one, Seen.one s⟩
  | step b ρ _ ih =>
    obtain ⟨ρ', h1, h2⟩ := ih
    refine ⟨Cube4.whole (symAxis s b) (if symNeg s b then -1 else 1) * ρ', (Rot.whole _ _).mul h1, Seen.mul ?_ h2⟩
    have := sym_turn s (b, fun _ => 1)
    unfold symTurn at this; rw [refl_const] at this; exact this
theorem Seen.sign {s g g'} (h : Seen s g g') : Perm.sign (g' 1) = Perm.sign (g 1) := by
  have e := congrArg Perm.sign h.1
  rw [map_mul, map_mul, mul_comm (Perm.sign (g' 1))] at e
  exact (mul_left_cancel e).symm

/-- the centre colours that one sees after the symmetry `s` -/
noncomputable def seeC (s : Fin 48) (c : Colours) : Colours := fun i => c ((SX s)⁻¹ i)
theorem Seen.colours {s g g'} (h : Seen s g g') (c) : seeC s (moveC g c) = moveC g' (seeC s c) := by
  funext i
  show c ((g 3)⁻¹ ((SX s)⁻¹ i)) = c ((SX s)⁻¹ ((g' 3)⁻¹ i))
  rw [← Perm.mul_apply, ← Perm.mul_apply, ← mul_inv_rev, ← mul_inv_rev, h.2]
theorem seeC_apply (s c i) : seeC s c (SX s i) = c i := by
  show c ((SX s)⁻¹ (SX s i)) = c i; rw [show (SX s)⁻¹ (SX s i) = i from (SX s).symm_apply_apply i]
/-- a statement about all places may be checked on the images -/
theorem all_seen {s} {p : Fin 24 → Prop} (h : ∀ i, p (SX s i)) (i) : p i := by
  have := h ((SX s)⁻¹ i); rwa [show SX s ((SX s)⁻¹ i) = i from (SX s).apply_symm_apply i] at this

/-! ## The move sets are closed under the symmetries -/

theorem symTurn_btm (s) (m) (h : MovesOf IsBTM m) : MovesOf IsBTM (symTurn s m) := by
  obtain ⟨⟨a, lo, hi, t⟩, h, rfl⟩ := h
  exact ⟨⟨symAxis s a, _, _, _⟩, (refl_ok (symRev s a) (symNeg s a) lo hi t).1 h,
    Prod.ext rfl (funext fun l => refl_block (symRev s a) (symNeg s a) lo hi t l)⟩
theorem symTurn_sstm (s) (m) (h : MovesOf IsSSTM m) : MovesOf IsSSTM (symTurn s m) := by
  obtain ⟨⟨a, lo, hi, t⟩, h, rfl⟩ := h
  exact ⟨⟨symAxis s a, _, _, _⟩, (refl_ok (symRev s a) (symNeg s a) lo hi t).2.1 h,
    Prod.ext rfl (funext fun l => refl_block (symRev s a) (symNeg s a) lo hi t l)⟩
theorem symTurn_obtm (s) (m) (h : MovesOf IsOBTM m) : MovesOf IsOBTM (symTurn s m) := by
  obtain ⟨⟨a, lo, hi, t⟩, ⟨h1, h2, h3, h4⟩, rfl⟩ := h
  have k := refl_ok (symRev s a) (symNeg s a) lo hi t
  have k1 := k.1 ⟨h1, h3, h4⟩
  exact ⟨⟨symAxis s a, _, _, _⟩, ⟨k1.1, k.2.2 h2, k1.2.1, k1.2.2⟩,
    Prod.ext rfl (funext fun l => refl_block (symRev s a) (symNeg s a) lo hi t l)⟩

/-! ## Stage 1 -/

/-- **Stage 1 does not change under the 48 symmetries.**  If `goal` turns into `goal'` under the symmetry `s`, up to a
rotation of the cube, then distances to `goal` turn into distances to `goal'`. -/
theorem Reach1.sym {s T n} {goal goal' : Colours → ℤˣ → Prop} {c p} (hT : ∀ m, T m → T (symTurn s m))
    (hg : ∀ c p, goal c p → ∃ R, Rot R ∧ goal' (moveC R (seeC s c)) (Perm.sign (R 1) * p))
    (h : Reach1 T n goal c p) : Reach1 T n goal' (seeC s c) p := by
  obtain ⟨w, hw, ρ, hρ, h⟩ := h
  obtain ⟨ρ', h1, h2⟩ := seen_rot s hρ
  obtain ⟨R, h3, h4⟩ := hg _ _ h
  have h5 := h2.mul (seen_run s w)
  refine ⟨w.map (symTurn s), ⟨fun m hm => ?_, by rw [List.length_map]; exact hw.2⟩, R * ρ', h3.mul h1, ?_⟩
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm; exact hT _ (hw.1 _ hm')
  · have e : moveC (R * ρ' * run (w.map (symTurn s))) (seeC s c) = moveC R (seeC s (moveC (ρ * run w) c)) := by
      rw [h5.colours, mul_assoc]; funext i
      show seeC s c ((R 3 * (ρ' * run (w.map (symTurn s))) 3)⁻¹ i) = _
      rw [mul_inv_rev, Perm.mul_apply]; rfl
    rw [e, mul_assoc, Pi.mul_apply, map_mul, h5.sign, mul_assoc]; exact h4

/-- Let `G` be a goal that does not change under the 16 symmetries that keep the axis B-F.  Then the distance to `G` does
not change under any of the 48 symmetries. -/
theorem Reach1.sym48 {T n} {G : Colours → ℤˣ → Prop} {c p} (s) (hT : ∀ m, T m → T (symTurn s m))
    (hG : ∀ s', Keeps s' → ∀ c p, G c p → G (seeC s' c) p) (h : Reach1 T n G c p) : Reach1 T n G (seeC s c) p := by
  refine Reach1.sym hT (fun c p hc => ?_) h
  obtain ⟨k, s', h1, h2⟩ := sym_regrip s
  have hR : Rot (regripTo k) := by
    unfold regripTo; split_ifs
    · exact Rot.one
    · exact Rot.whole _ _
  refine ⟨regripTo k, hR, ?_⟩
  have e : moveC (regripTo k) (seeC s c) = seeC s' c := by
    funext i
    show c ((SX s)⁻¹ ((regripTo k 3)⁻¹ i)) = c ((SX s')⁻¹ i)
    have : SX s' = regripTo k 3 * SX s := Equiv.ext fun i => (h2 i).symm
    rw [this, mul_inv_rev, Perm.mul_apply]
  rw [e, hR.mate.2, one_mul]; exact hG s' h1 c p hc
/-- the distance does not change if the colours are changed in a way that keeps the goal -/
theorem Reach1.recolour {T n} {G : Colours → ℤˣ → Prop} {c p} {κ : Fin 6 → Fin 6}
    (hG : ∀ c p, G c p → G (fun i => κ (c i)) p) (h : Reach1 T n G c p) : Reach1 T n G (fun i => κ (c i)) p := by
  obtain ⟨w, hw, ρ, hρ, h⟩ := h
  exact ⟨w, hw, ρ, hρ, hG _ _ h⟩

/-! ## Stage 2 -/

theorem OnAxis.sym {c P X} (s) (h : OnAxis c P X) : OnAxis (seeC s c) P (symAxis s X) := by
  refine all_seen (s := s) fun i => ?_
  rw [seeC_apply, h i, SX_apply, sym_face]
  exact ⟨fun e => by rw [e], fun e => symAxis_inj s _ _ e⟩
theorem InP12.sym {c P s} (hs : Keeps s) (h : InP12 c P) : InP12 (seeC s c) P := by
  obtain ⟨α, β, γ, ε, n0, n1, h⟩ := h
  obtain ⟨α', β', γ', ε', n0', n1', h'⟩ := sym_pattern s hs α β γ ε n0 n1
  refine ⟨α', β', γ', ε', n0', n1', all_seen (s := s) fun i hi => ?_⟩
  have hi' : axisOf (face 3 i) = 2 := by
    rw [SX_apply, sym_face] at hi; exact symAxis_inj s _ _ (hi.trans hs.symm)
  have e := h' i hi'
  rw [seeC_apply, h i hi', SX_apply]
  unfold inPattern at e
  exact ⟨fun h1 => by rw [h1, beq_self_eq_true] at e; exact beq_iff_eq.1 e,
    fun h1 => by rw [h1, beq_self_eq_true] at e; exact beq_iff_eq.1 e.symm⟩
theorem Target.sym {P c p s} (hs : Keeps s) (h : Target P c p) : Target P (seeC s c) p :=
  ⟨by have := h.1.sym s; rwa [hs] at this, fun Q => let ⟨X, hX⟩ := h.2.1 Q; ⟨_, hX.sym s⟩, h.2.2.1.sym hs, h.2.2.2⟩

theorem SW_mate (s) : SW s * mate = mate * SW s := Equiv.ext fun i => sym_mate s i
/-- **Stage 2 does not change under the 16 symmetries that keep the axis B-F.** -/
theorem Good.sym {s T n P c p} (hs : Keeps s) (hT : ∀ m, T m → T (symTurn s m)) (h : Good T n P c p) :
    Good T n P (seeC s c) p := by
  intro M hM
  have hM' : Pairing ((SW s)⁻¹ * M * SW s) := by
    constructor
    · intro i; simp only [Perm.mul_apply]
      rw [show SW s ((SW s)⁻¹ (M (SW s i))) = M (SW s i) from (SW s).apply_symm_apply _, hM.1]
      exact (SW s).symm_apply_apply i
    · intro i e; simp only [Perm.mul_apply] at e
      exact hM.2 (SW s i) (by rw [Perm.inv_eq_iff_eq] at e; exact e)
  obtain ⟨φ, h1, h2, w, hw, ρ, hρ, h3, h4⟩ := h _ hM'
  obtain ⟨ρ', r1, r2⟩ := seen_rot s hρ
  have h5 := r2.mul (seen_run s w)
  have hm : (SW s)⁻¹ * mate * SW s = mate := by rw [mul_assoc, ← SW_mate, inv_mul_cancel_left]
  refine ⟨SW s * φ * (SW s)⁻¹, ?_, ?_, w.map (symTurn s), ⟨fun m hm => ?_, by rw [List.length_map]; exact hw.2⟩, ρ', r1, ?_⟩
  · calc SW s * φ * (SW s)⁻¹ * mate * (SW s * φ * (SW s)⁻¹)⁻¹
        = SW s * (φ * ((SW s)⁻¹ * mate * SW s) * φ⁻¹) * (SW s)⁻¹ := by group
      _ = M := by rw [hm, h1]; group
  · rw [map_mul, map_mul, map_inv, mul_comm (Perm.sign (SW s)), mul_inv_cancel_right, h2]
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm; exact hT _ (hw.1 _ hm')
  · have e : (ρ' * run (w.map (symTurn s))) 1 * (SW s * φ * (SW s)⁻¹) = SW s * ((ρ * run w) 1 * φ) * (SW s)⁻¹ := by
      rw [← mul_assoc, ← mul_assoc, ← h5.1]; group
    have hl : ∀ i, low ((SW s)⁻¹ i) = low i ∨ low ((SW s)⁻¹ i) = !low i := fun i => by
      cases low ((SW s)⁻¹ i) <;> cases low i <;> simp
    constructor
    · rw [e]
      have a1 : ∀ i, SW s ((SW s)⁻¹ i) = i := fun i => (SW s).apply_symm_apply i
      rcases sym_low s hs with k | k <;> rcases h3 with h3 | h3
      · refine Or.inl fun i => ?_
        rw [Perm.mul_apply, Perm.mul_apply, SW_apply, k, h3, ← k, ← SW_apply, a1]
      · refine Or.inr fun i => ?_
        rw [Perm.mul_apply, Perm.mul_apply, SW_apply, k, h3, ← k ((SW s)⁻¹ i), ← SW_apply, a1]
      · refine Or.inl fun i => ?_
        rw [Perm.mul_apply, Perm.mul_apply, SW_apply, k, h3, ← k, ← SW_apply, a1]
      · refine Or.inr fun i => ?_
        rw [Perm.mul_apply, Perm.mul_apply, SW_apply, k, h3, ← k ((SW s)⁻¹ i), ← SW_apply, a1]
    · rw [e, ← h5.colours, map_mul, map_mul, map_inv, mul_comm (Perm.sign (SW s)), mul_inv_cancel_right]
      exact h4.sym hs

/-- **Only the column matters**: the places of the three pairs of colours, and of the first colour of the pair `P`. -/
theorem Good.column {T n P c c' p} (h1 : ∀ i, axisOf (c i) = axisOf (c' i)) (h2 : ∀ i, c i = first P ↔ c' i = first P)
    (h : Good T n P c p) : Good T n P c' p := by
  intro M hM
  obtain ⟨φ, a, b, w, hw, ρ, hρ, h3, h4, h5, ⟨α, β, γ, ε, n0, n1, h6⟩, h7⟩ := h M hM
  refine ⟨φ, a, b, w, hw, ρ, hρ, h3, fun i => ?_, fun Q => ?_, ⟨α, β, γ, ε, n0, n1, fun i hi => ?_⟩, h7⟩
  · exact (iff_of_eq (congrArg (· = P) (h1 _).symm)).trans (h4 i)
  · obtain ⟨X, hX⟩ := h5 Q
    exact ⟨X, fun i => (iff_of_eq (congrArg (· = Q) (h1 _).symm)).trans (hX i)⟩
  · exact (h2 _).symm.trans (h6 i hi)
/-- **Changes of the colours.**  Let `κ` permute the colours, map opposite colours to opposite colours, and keep the
pair `P`.  Then a column is good if and only if the recoloured column is. -/
theorem Good.recolour {T n P c p} {κ : Fin 6 → Fin 6} {π : Fin 3 → Fin 3} (hκ : ∀ x y, κ x = κ y → x = y)
    (hπ : ∀ x, axisOf (κ x) = π (axisOf x)) (hi : ∀ x y, π x = π y → x = y) (hP : π P = P) (h : Good T n P c p) :
    Good T n P (fun i => κ (c i)) p := by
  intro M hM
  obtain ⟨φ, a, b, w, hw, ρ, hρ, h3, h4, h5, ⟨α, β, γ, ε, n0, n1, h6⟩, h7⟩ := h M hM
  have on : ∀ Q X, OnAxis (moveC (ρ * run w) c) Q X → OnAxis (moveC (ρ * run w) fun i => κ (c i)) (π Q) X := by
    intro Q X hX i
    refine Iff.trans ?_ (hX i)
    show axisOf (κ _) = π Q ↔ _
    rw [hπ]; exact ⟨fun e => hi _ _ e, fun e => congrArg π e⟩
  have onto : ∀ Q, ∃ Q', π Q' = Q := Finite.injective_iff_surjective.1 fun x y => hi x y
  refine ⟨φ, a, b, w, hw, ρ, hρ, h3, ?_, fun Q => ?_, ?_, h7⟩
  · have := on P 2 h4; rwa [hP] at this
  · obtain ⟨Q', rfl⟩ := onto Q
    obtain ⟨X, hX⟩ := h5 Q'
    exact ⟨X, on _ _ hX⟩
  · have two := two_colours
    have a1 : axisOf (κ (first P)) = P := by rw [hπ, axisOf_first, hP]
    have inP : ∀ i, axisOf (face 3 i) = 2 → axisOf (moveC (ρ * run w) c i) = P := fun i hi => (h4 i).2 hi
    by_cases e : κ (first P) = first P
    · refine ⟨α, β, γ, ε, n0, n1, fun i hi => ?_⟩
      rw [← h6 i hi]
      show κ _ = first P ↔ _
      exact ⟨fun h => hκ _ _ (h.trans e.symm), fun h => (congrArg κ h).trans e⟩
    · refine ⟨α, β, γ, !ε, n0, n1, fun i hi => ?_⟩
      have e2 := (two _ _ a1).resolve_left e
      have : κ (moveC (ρ * run w) c i) = first P ↔ ¬moveC (ρ * run w) c i = first P := by
        constructor
        · intro h h'; rw [h'] at h; exact e h
        · intro h
          have h8 := (two _ _ (inP i hi)).resolve_left h
          have a2 : axisOf (κ (moveC (ρ * run w) c i)) = P := by rw [hπ, inP i hi, hP]
          rcases two _ _ a2 with h9 | h9
          · exact h9
          · exact absurd (hκ _ _ (h9.trans e2.symm)) h
      refine Iff.trans this ?_
      rw [h6 i hi]
      generalize ((α && bitX i) ^^ (β && bitY i) ^^ (γ && bitZ i)) = v
      cases v <;> cases ε <;> simp

/-! ## Merged stage 3 -/

/-- the four goals for the centres, as `Goal3` states them -/
theorem goal_iff (c : Colours) : (c = face 3 ∨ ∃ a, c = moveC (whole a 2) (face 3)) ↔ ∃ k, c = goalC k := by
  constructor
  · rintro (h | ⟨a, h⟩)
    · exact ⟨0, h.trans (funext fun i => (goalC_spec i).1.symm)⟩
    · exact ⟨a.succ, h.trans (funext fun i => ((goalC_spec i).2 a).symm)⟩
  · rintro ⟨k, h⟩
    refine Fin.cases (fun h => ?_) (fun a h => ?_) k h
    · exact Or.inl (h.trans (funext fun i => (goalC_spec i).1))
    · exact Or.inr ⟨a, h.trans (funext fun i => (goalC_spec i).2 a)⟩
/-- the state that one sees after the symmetry `s`, with the colours changed by `symCol s e` -/
noncomputable def see3 (s : Fin 48) (e : Fin 3 → Bool) (c : Colours) : Colours := fun i => symCol s e (seeC s c i)

/-- **Merged stage 3 does not change under these 64 maps.**  The programs call them "16 geometric x 4 recolourings". -/
theorem Near3.sym {s e T n M c b} (hs : Keeps3 s e) (hT : ∀ m, T m → m ∈ T33 ∧ T (symTurn s m)) (h : Near3 T n M c b) :
    Near3 T n (SW s * M * (SW s)⁻¹) (see3 s e c) b := by
  obtain ⟨w, hw, h1, h2, h3⟩ := h
  have h5 := seen_run s w
  refine ⟨w.map (symTurn s), ⟨fun m hm => ?_, by rw [List.length_map]; exact hw.2⟩, ?_, ?_, ?_⟩
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm; exact (hT _ (hw.1 _ hm')).2
  · have e1 : run (w.map (symTurn s)) 1 = SW s * run w 1 * (SW s)⁻¹ := by rw [h5.1]; group
    calc _ = SW s * (run w 1 * M * (run w 1)⁻¹) * (SW s)⁻¹ := by rw [e1]; group
      _ = mate := by rw [h1, SW_mate]; group
  · have : (w.map (symTurn s)).map chi = w.map chi := by
      rw [List.map_map]
      exact List.map_congr_left fun m hm => sym_chi s hs.1 m (hT m (hw.1 m hm)).1
    rw [this]; exact h2
  · rw [goal_iff] at h3 ⊢
    obtain ⟨k, h3⟩ := h3
    obtain ⟨k', hk⟩ := hs.2 k
    refine ⟨k', ?_⟩
    have e2 : moveC (run (w.map (symTurn s))) (see3 s e c) = see3 s e (moveC (run w) c) := by
      unfold see3; rw [h5.colours]; rfl
    rw [e2, h3]
    funext i
    refine all_seen (s := s) (p := fun i => see3 s e (goalC k) i = goalC k' i) (fun i => ?_) i
    show symCol s e (seeC s (goalC k) (SX s i)) = _
    rw [seeC_apply, hk]; rfl

/-- the starts of merged stage 3 are mapped to starts -/
theorem Start3.sym {s e M c} (hs : Keeps s) (h : Start3 M c) : Start3 (SW s * M * (SW s)⁻¹) (see3 s e c) := by
  obtain ⟨⟨φ, h1, h2, h3⟩, hb, hon, hin⟩ := h
  have a1 : ∀ i, SW s ((SW s)⁻¹ i) = i := fun i => (SW s).apply_symm_apply i
  have on : ∀ P, OnAxis (see3 s e c) (symAxis s P) (symAxis s P) := fun P i => by
    refine Iff.trans ?_ ((hon P).sym s i)
    show axisOf (symCol s e _) = _ ↔ _
    rw [symCol_axis]
    exact ⟨fun h => symAxis_inj s _ _ h, fun h => congrArg _ h⟩
  refine ⟨⟨SW s * φ * (SW s)⁻¹, ?_, ?_, ?_⟩, ?_, fun P => ?_, ?_⟩
  · rcases sym_low s hs with k | k <;> intro i <;> rw [Perm.mul_apply, Perm.mul_apply, SW_apply, k, h1]
    · rw [← k, ← SW_apply, a1]
    · rw [← k, ← SW_apply, a1]
  · rw [map_mul, map_mul, map_inv, mul_comm (Perm.sign (SW s)), mul_inv_cancel_right, h2]
  · have hm : (SW s)⁻¹ * mate * SW s = mate := by rw [mul_assoc, ← SW_mate, inv_mul_cancel_left]
    calc SW s * M * (SW s)⁻¹ = SW s * (φ * ((SW s)⁻¹ * mate * SW s) * φ⁻¹) * (SW s)⁻¹ := by rw [hm, h3]
      _ = _ := by group
  · intro k
    obtain ⟨k', hk'⟩ : ∃ k', symCol s e k' = k := Finite.injective_iff_surjective.1 (fun x y => symCol_inj s e x y) k
    rw [← hb k']
    refine Finset.card_bij (fun i _ => (SX s)⁻¹ i) (fun i hi => ?_) (fun i _ j _ e => (SX s)⁻¹.injective e) fun j hj => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, symCol_inj s e _ _ ?_⟩
      rw [hk']; exact (Finset.mem_filter.1 hi).2
    · refine ⟨SX s j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, (SX s).symm_apply_apply j⟩
      show symCol s e (seeC s c (SX s j)) = k
      rw [seeC_apply, (Finset.mem_filter.1 hj).2, hk']
  · obtain ⟨Q, rfl⟩ : ∃ Q, symAxis s Q = P := Finite.injective_iff_surjective.1 (fun x y => symAxis_inj s x y) P
    exact on Q
  · obtain ⟨α, β, γ, ε, n0, n1, h6⟩ := hin.sym hs
    have h22 : symAxis s 2 = 2 := hs
    have ax : ∀ i, axisOf (face 3 i) = 2 → axisOf (seeC s c i) = 2 := fun i hi =>
      ((hon 2).sym s i).2 (by rw [h22, hi])
    have a2 : axisOf (symCol s e (first 2)) = 2 := by rw [symCol_axis, axisOf_first, h22]
    by_cases e1 : symCol s e (first 2) = first 2
    · refine ⟨α, β, γ, ε, n0, n1, fun i hi => ?_⟩
      rw [← h6 i hi]
      exact ⟨fun h => symCol_inj s e _ _ (h.trans e1.symm), fun h => (congrArg _ h).trans e1⟩
    · refine ⟨α, β, γ, !ε, n0, n1, fun i hi => ?_⟩
      have e2 := (two_colours _ _ a2).resolve_left e1
      have : see3 s e c i = first 2 ↔ ¬seeC s c i = first 2 := by
        constructor
        · intro h h'; exact e1 ((congrArg (symCol s e) h').symm.trans h)
        · intro h
          have a3 : axisOf (symCol s e (seeC s c i)) = 2 := by rw [symCol_axis, ax i hi, h22]
          rcases two_colours _ _ a3 with h9 | h9
          · exact h9
          · exact absurd (symCol_inj s e _ _ (h9.trans e2.symm)) h
      refine Iff.trans this ?_
      rw [h6 i hi]
      generalize ((α && bitX i) ^^ (β && bitY i) ^^ (γ && bitZ i)) = v
      cases v <;> cases ε <;> simp

/-! ## The goals and the move sets of the three bounds

These are the cases that the programs use: every goal of stage 1 that occurs in `UpperBounds/Axioms.lean` keeps its
distances under all 48 symmetries, and merged stage 3 keeps its distances under the 64 maps, for each move set. -/

/-- BTM, stage 1 -/
theorem sym_btm_stage1 (s) {n k c p} (h : Reach1 (MovesOf IsBTM) n (fun c p => OnAxis c 2 2 ∧ Good (· ∈ T47) k 2 c p) c p) :
    Reach1 (MovesOf IsBTM) n (fun c p => OnAxis c 2 2 ∧ Good (· ∈ T47) k 2 c p) (seeC s c) p :=
  h.sym48 s (symTurn_btm s) fun s' hs' _ _ h => ⟨by have := h.1.sym s'; rwa [hs'] at this, h.2.sym hs' (symTurn_T47 s' hs')⟩
/-- OBTM, stage 1 -/
theorem sym_obtm_stage1 (s) {n c p} (h : Reach1 (MovesOf IsOBTM) n (Target 2) c p) :
    Reach1 (MovesOf IsOBTM) n (Target 2) (seeC s c) p := h.sym48 s (symTurn_obtm s) fun _ hs' _ _ h => h.sym hs'
/-- SSTM, the two routes of stage 1 -/
theorem sym_sstm_p12 (s) {n P c p} (h : Reach1 (MovesOf IsSSTM) n (Target P) c p) :
    Reach1 (MovesOf IsSSTM) n (Target P) (seeC s c) p := h.sym48 s (symTurn_sstm s) fun _ hs' _ _ h => h.sym hs'
theorem sym_sstm_zg (s) {n k P c p} (h : Reach1 (MovesOf IsSSTM) n (fun c p => OnAxis c P 2 ∧ Good (· ∈ T28s) k P c p) c p) :
    Reach1 (MovesOf IsSSTM) n (fun c p => OnAxis c P 2 ∧ Good (· ∈ T28s) k P c p) (seeC s c) p :=
  h.sym48 s (symTurn_sstm s) fun s' hs' _ _ h =>
    ⟨by have := h.1.sym s'; rwa [hs'] at this, h.2.sym hs' (symTurn_T28s s' hs')⟩
/-- merged stage 3 in BTM, OBTM and SSTM -/
theorem sym_stage3_btm {s e n M c b} (hs : Keeps3 s e) (h : Near3 (· ∈ T33) n M c b) :
    Near3 (· ∈ T33) n (SW s * M * (SW s)⁻¹) (see3 s e c) b := h.sym hs fun m hm => ⟨hm, symTurn_T33 s hs.1 m hm⟩
theorem sym_stage3_obtm {s e n M c b} (hs : Keeps3 s e) (h : Near3 (· ∈ T20o) n M c b) :
    Near3 (· ∈ T20o) n (SW s * M * (SW s)⁻¹) (see3 s e c) b :=
  h.sym hs fun m hm => ⟨T20o_sub m hm, symTurn_T20o s hs.1 m hm⟩
theorem sym_stage3_sstm {s e n M c b} (hs : Keeps3 s e) (h : Near3 (· ∈ T20s) n M c b) :
    Near3 (· ∈ T20s) n (SW s * M * (SW s)⁻¹) (see3 s e c) b :=
  h.sym hs fun m hm => ⟨T20s_sub m hm, symTurn_T20s s hs.1 m hm⟩

end Cube4
