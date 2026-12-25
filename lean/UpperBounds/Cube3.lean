import UpperBounds.Wings
import UpperBounds.Cube3Data

/-! # A paired cube is a 3x3x3

`paired_is_face`: if the centres are solved, the two wings of every edge are together, and two signs are right, then
the position can be made from the solved cube by face turns.  The proof first repairs the corners by face turns and
then the edges, by explicit words of face turns that make a 3-cycle of edges, or flip two edges, and leave the
corners alone.  Nothing here uses an axiom of this project. -/
namespace Cube4
open Equiv

/-! ## Permutations of the 12 edges -/

def loT : ℕ := 854193486773192736
def edT : ℕ := 57748845294501228808236970512
/-- the LOW place of edge `j` -/
def lo (j : Fin 12) : Fin 24 := ⟨(loT >>> (5 * j.val)) % 32 % 24, Nat.mod_lt _ (by decide)⟩
/-- the edge of a wing place -/
def ed (i : Fin 24) : Fin 12 := ⟨(edT >>> (4 * i.val)) % 16 % 12, Nat.mod_lt _ (by decide)⟩
theorem low_lo : ∀ j, low (lo j) = true := by decide +kernel
theorem ed_lo : ∀ j, ed (lo j) = j := by decide +kernel
theorem ed_mate : ∀ i, ed (mate i) = ed i := by decide +kernel
theorem lo_ed : ∀ i, low i = true → lo (ed i) = i := by decide +kernel
theorem lo_ed' : ∀ i, low i = false → mate (lo (ed i)) = i := by decide +kernel

/-- a permutation of the edges, made without flips -/
def liftFun (σ : Perm (Fin 12)) (i : Fin 24) : Fin 24 := if low i then lo (σ (ed i)) else mate (lo (σ (ed i)))
theorem liftFun_low (σ i) (h : low i = true) : liftFun σ i = lo (σ (ed i)) := ite_eq_left h
theorem liftFun_high (σ i) (h : low i = false) : liftFun σ i = mate (lo (σ (ed i))) := by
  unfold liftFun; rw [h]; rfl
theorem liftFun_mul (σ τ i) : liftFun (σ * τ) i = liftFun σ (liftFun τ i) := by
  cases h : low i
  · rw [liftFun_high _ _ h, liftFun_high τ _ h, liftFun_high σ _ (by rw [low_mate, low_lo]; rfl), ed_mate, ed_lo]; rfl
  · rw [liftFun_low _ _ h, liftFun_low τ _ h, liftFun_low σ _ (low_lo _), ed_lo]; rfl
theorem liftFun_one (i) : liftFun 1 i = i := by
  cases h : low i
  · rw [liftFun_high _ _ h]; exact lo_ed' i h
  · rw [liftFun_low _ _ h]; exact lo_ed i h
attribute [irreducible] lo ed
theorem liftFun_inv (σ i) : liftFun σ⁻¹ (liftFun σ i) = i := by rw [← liftFun_mul, inv_mul_cancel, liftFun_one]
theorem liftFun_inv' (σ i) : liftFun σ (liftFun σ⁻¹ i) = i := by rw [← liftFun_mul, mul_inv_cancel, liftFun_one]
def liftPerm (σ : Perm (Fin 12)) : Perm (Fin 24) := ⟨liftFun σ, liftFun σ⁻¹, liftFun_inv σ, liftFun_inv' σ⟩
theorem liftPerm_apply (σ i) : liftPerm σ i = liftFun σ i := rfl
/-- `liftFun` as a homomorphism from the permutations of the edges to those of the wings -/
def lift : Perm (Fin 12) →* Perm (Fin 24) where
  toFun := liftPerm
  map_one' := Equiv.ext fun i => by rw [liftPerm_apply, liftFun_one, Perm.one_apply]
  map_mul' σ τ := Equiv.ext fun i => by
    rw [Perm.mul_apply, liftPerm_apply, liftPerm_apply, liftPerm_apply, liftFun_mul]
theorem lift_apply (σ i) : lift σ i = liftFun σ i := rfl
theorem lift_lo (σ j) : lift σ (lo j) = lo (σ j) := by
  rw [lift_apply, liftFun_low _ _ (low_lo j), ed_lo]
theorem lift_low (σ) : LowPres (lift σ) := fun i => by
  rw [lift_apply]
  cases h : low i
  · rw [liftFun_high _ _ h, low_mate, low_lo]; rfl
  · rw [liftFun_low _ _ h, low_lo]
theorem lift_comm (σ i) : lift σ (mate i) = mate (lift σ i) := by
  rw [lift_apply, lift_apply]
  cases h : low i
  · rw [liftFun_high _ _ h, liftFun_low _ _ (by rw [low_mate, h]; rfl), ed_mate, mate_mate']
  · rw [liftFun_low _ _ h, liftFun_high _ _ (by rw [low_mate, h]; rfl), ed_mate]
theorem lowSign_lift (σ) : lowSign (lift σ) = Perm.sign σ := by
  let f : Fin 12 ↪ Fin 24 := ⟨lo, fun x y h => by rw [← ed_lo x, h, ed_lo]⟩
  have : lowPart (lift σ) = σ.viaFintypeEmbedding f := by
    refine Equiv.ext fun i => ?_
    rw [lowPart_apply (lift_low σ)]
    by_cases h : low i = true
    · rw [ite_eq_left h]
      have e : i = f (ed i) := (lo_ed i h).symm
      rw [e, Perm.viaFintypeEmbedding_apply_image]; exact lift_lo σ (ed i)
    · rw [ite_eq_right h, Perm.viaFintypeEmbedding_apply_notMem_range]
      rintro ⟨j, hj⟩; exact h (hj ▸ low_lo j)
  unfold lowSign; rw [this, Perm.viaFintypeEmbedding_sign]

/-- whole edges moved without flips: such a permutation comes from a permutation of the edges -/
theorem exists_lift {α : Perm (Fin 24)} (h : LowPres α) (hc : ∀ i, α (mate i) = mate (α i)) : ∃ σ, α = lift σ := by
  have k : ∀ β : Perm (Fin 24), LowPres β → ∀ j, lo (ed (β (lo j))) = β (lo j) :=
    fun β hβ j => lo_ed _ ((hβ _).trans (low_lo j))
  let σ : Perm (Fin 12) := ⟨fun j => ed (α (lo j)), fun j => ed (α⁻¹ (lo j)), fun j => by
      show ed (α⁻¹ (lo (ed (α (lo j))))) = j
      rw [k α h, show α⁻¹ (α (lo j)) = lo j from α.symm_apply_apply _, ed_lo], fun j => by
      show ed (α (lo (ed (α⁻¹ (lo j))))) = j
      rw [k α⁻¹ h.inv, show α (α⁻¹ (lo j)) = lo j from α.apply_symm_apply _, ed_lo]⟩
  have hl : ∀ j, lift σ (lo j) = α (lo j) := fun j => by rw [lift_lo]; exact k α h j
  refine ⟨σ, Equiv.ext fun i => ?_⟩
  cases hi : low i
  · rw [← lo_ed' i hi, hc, lift_comm, hl]
  · rw [← lo_ed i hi, hl]

/-- a subgroup that contains all `s_x s_1`, with `s_x = swap 0 x`, contains the alternating group
(`alt_le` of `GodsNumber/Lower.lean`, for 12 points) -/
theorem alt_le12 (H : Subgroup (Perm (Fin 12)))
    (h : ∀ x : Fin 12, 2 ≤ x.val → swap 0 x * swap 0 1 ∈ H) : alternatingGroup (Fin 12) ≤ H := by
  have h1 : ∀ x : Fin 12, x ≠ 0 → swap 0 x * swap 0 1 ∈ H := fun x hx => by
    by_cases h2 : 2 ≤ x.val
    · exact h x h2
    · have : x = 1 := by ext; have : x.val ≠ 0 := fun e => hx (Fin.ext e); simp; omega
      subst this; rw [swap_mul_self]; exact H.one_mem
  have h2 : ∀ x y : Fin 12, x ≠ 0 → y ≠ 0 → swap 0 x * swap 0 y ∈ H := fun x y hx hy => by
    have := H.mul_mem (h1 x hx) (H.inv_mem (h1 y hy))
    rwa [mul_inv_rev, swap_inv, swap_inv, mul_assoc, ← mul_assoc (swap 0 1), swap_mul_self, one_mul] at this
  have h3 : ∀ a b : Fin 12, a ≠ 0 → b ≠ 0 → a ≠ b → swap a b = swap 0 a * swap 0 b * swap 0 a :=
    fun a b ha hb hab => by
      have := swap_mul_swap_mul_swap (x := b) (y := 0) (z := a) hb hab.symm
      rw [swap_comm 0 b]; exact this.symm
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ hσ
  obtain ⟨p, hp⟩ := hσ.isCycle.nonempty_supportFinset
  have e := (hσ.eq_swap_mul_swap_iff_mem_supportFinset).2 hp
  have nd := (hσ.nodup_iff_mem_supportFinset).2 hp
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ : ∃ a b c : Fin 12, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      σ = swap a b * swap a c := by
    refine ⟨σ p, p, σ (σ p), ?_, ?_, ?_, ?_⟩
    · intro h; simp [h] at nd
    · intro h; simp [← h] at nd
    · intro h; simp [← h] at nd
    · rwa [swap_comm (σ p) p]
  clear e nd hp
  show swap a b * swap a c ∈ H
  by_cases ha : a = 0
  · subst ha; exact h2 b c hab.symm hac.symm
  by_cases hb : b = 0
  · subst hb; rw [swap_comm a 0, h3 a c ha hbc.symm hac]
    have := h2 c a hbc.symm ha
    rwa [← mul_assoc, ← mul_assoc, swap_mul_self, one_mul]
  by_cases hc : c = 0
  · subst hc; rw [swap_comm a 0, h3 a b ha hb hab, mul_assoc, swap_mul_self, mul_one]; exact h2 a b ha hb
  rw [h3 a b ha hb hab, h3 a c ha hc hac]
  have := H.mul_mem (h2 a b ha hb) (h2 c a hc ha)
  convert this using 1
  simp only [mul_assoc]; rw [← mul_assoc (swap 0 a) (swap 0 a), swap_mul_self, one_mul]

/-! ## Products of face turns -/

/-- `f` is a product of face turns -/
def FaceElt (f : Gam) : Prop := ∃ fs : List Block, (∀ b ∈ fs, IsFace b) ∧ f = blk fs
theorem blk_append (u w : List Block) : blk (u ++ w) = blk w * blk u := by
  induction u with
  | nil => simp [blk]
  | cons b u ih => simp [blk, ih, mul_assoc]
theorem FaceElt.one : FaceElt 1 := ⟨[], by simp, rfl⟩
theorem FaceElt.mul {f g} : FaceElt f → FaceElt g → FaceElt (f * g) := by
  rintro ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
  exact ⟨w ++ u, fun b hb => (List.mem_append.1 hb).elim (hw b) (hu b), (blk_append _ _).symm⟩
theorem IsFace.inv {b : Block} (h : IsFace b) : IsFace b.inv :=
  ⟨h.1, h.2.1, fun e => h.2.2 (neg_eq_zero.1 e)⟩
theorem FaceElt.inv {f} : FaceElt f → FaceElt f⁻¹ := by
  rintro ⟨u, hu, rfl⟩
  induction u with
  | nil => simpa [blk] using FaceElt.one
  | cons b u ih =>
    rw [blk, mul_inv_rev]
    refine FaceElt.mul ⟨[b.inv], ?_, ?_⟩ (ih fun x hx => hu x (by simp [hx]))
    · intro x hx; rw [List.mem_singleton.1 hx]; exact (hu b (by simp)).inv
    · simp [blk, Block.inv_perm]

/-- the flips made by a face turn: a quarter turn of F or B flips its four edges -/
def flipFun (a : Fin 3) (l t : Fin 4) (i : Fin 24) : Fin 24 :=
  if a = 2 ∧ (t = 1 ∨ t = 3) ∧ (l = 0 ∨ l = 3) ∧ lay 2 1 i = l then mate i else i
theorem flipFun_flipFun : ∀ a l t i, flipFun a l t (flipFun a l t i) = i := by decide +kernel
def turnFlip (a : Fin 3) (l t : Fin 4) : Perm (Fin 24) :=
  ⟨flipFun a l t, flipFun a l t, flipFun_flipFun a l t, flipFun_flipFun a l t⟩

theorem face_gen : ∀ (a : Fin 3) (l t : Fin 4), (l = 0 ∨ l = 3) →
    LowPres ((Block.mk a l l t).perm 1 * turnFlip a l t) ∧
    (∀ i, ((Block.mk a l l t).perm 1 * turnFlip a l t) (mate i) =
      mate (((Block.mk a l l t).perm 1 * turnFlip a l t) i)) ∧
    (∀ i, turnFlip a l t i = i ∨ turnFlip a l t i = mate i) ∧ Perm.sign (turnFlip a l t) = 1 ∧
    lowSign ((Block.mk a l l t).perm 1 * turnFlip a l t) = Perm.sign ((Block.mk a l l t).perm 0) := by
  decide +kernel
theorem face_centres : ∀ (a : Fin 3) (l t : Fin 4), (l = 0 ∨ l = 3) →
    ∀ i, face 3 ((Block.mk a l l t).perm 3 i) = face 3 i := by decide +kernel

/-- the wings are moved edge by edge, an even number of edges is flipped, and the permutation of the edges has the
sign of the corner permutation -/
def Legal (g : Gam) : Prop := ∃ α ε, g 1 = α * ε ∧ LowPres α ∧ (∀ i, α (mate i) = mate (α i)) ∧ Flip ε ∧
  Perm.sign ε = 1 ∧ lowSign α = Perm.sign (g 0)

theorem Flip.one : Flip 1 := fun _ => Or.inl rfl
theorem Flip.mul {ε ε'} (h : Flip ε) (h' : Flip ε') : Flip (ε * ε') := fun i => by
  rw [Perm.mul_apply]
  rcases h' i with e | e <;> rw [e]
  · exact h i
  · rcases h (mate i) with e | e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl (mate_mate' i)
theorem comm_inv {α : Perm (Fin 24)} (h : ∀ i, α (mate i) = mate (α i)) (i) : α⁻¹ (mate i) = mate (α⁻¹ i) := by
  rw [Perm.inv_eq_iff_eq, h, show α (α⁻¹ i) = i from α.apply_symm_apply i]
theorem Flip.conj {ε α} (h : Flip ε) (hc : ∀ i, α (mate i) = mate (α i)) : Flip (α⁻¹ * ε * α) := fun i => by
  have e0 : α⁻¹ (α i) = i := α.symm_apply_apply i
  simp only [Perm.mul_apply]
  rcases h (α i) with e | e <;> rw [e]
  · exact Or.inl e0
  · right; rw [comm_inv hc, e0]

theorem Legal.one : Legal 1 :=
  ⟨1, 1, rfl, LowPres.one, fun _ => rfl, Flip.one, map_one _, by rw [lowSign_one]; exact (map_one _).symm⟩
theorem Legal.mul {g h} : Legal g → Legal h → Legal (g * h) := by
  rintro ⟨α, ε, e1, a1, a2, a3, a4, a5⟩ ⟨α', ε', e1', b1, b2, b3, b4, b5⟩
  refine ⟨α * α', α'⁻¹ * ε * α' * ε', ?_, a1.mul b1, fun i => ?_, (a3.conj b2).mul b3, ?_, ?_⟩
  · rw [Pi.mul_apply, e1, e1']; group
  · simp only [Perm.mul_apply, b2, a2]
  · simp only [map_mul, map_inv, a4, b4, mul_one, inv_mul_cancel]
  · rw [lowSign_mul a1 b1, a5, b5, Pi.mul_apply, map_mul]
theorem IsFace.legal {b : Block} (h : IsFace b) : Legal b.perm := by
  obtain ⟨a, l, l', t⟩ := b
  obtain ⟨h1, h2, -⟩ := h
  obtain rfl : l = l' := h1
  obtain ⟨g1, g2, g3, g4, g5⟩ := face_gen a l t h2
  refine ⟨_, turnFlip a l t, ?_, g1, g2, g3, g4, g5⟩
  rw [mul_assoc, Flip.mul_self g3, mul_one]
theorem FaceElt.legal {f} : FaceElt f → Legal f := by
  rintro ⟨u, hu, rfl⟩
  induction u with
  | nil => exact Legal.one
  | cons b u ih => exact (ih fun x hx => hu x (by simp [hx])).mul (hu b (by simp)).legal
theorem FaceElt.centres {f} : FaceElt f → ∀ i, face 3 (f 3 i) = face 3 i := by
  rintro ⟨u, hu, rfl⟩
  induction u with
  | nil => exact fun _ => rfl
  | cons b u ih =>
    intro i
    rw [blk, Pi.mul_apply, Perm.mul_apply, ih fun x hx => hu x (by simp [hx])]
    obtain ⟨a, l, l', t⟩ := b
    obtain ⟨h1, h2, -⟩ := hu _ (List.mem_cons_self ..)
    obtain rfl : l = l' := h1
    exact face_centres a l t h2 i

/-- the two stickers of a wing move together -/
theorem wing_two : ∀ (a : Fin 3) (i : Fin 24), r a 2 i = r a 1 i ∧ lay a 2 i = lay a 1 i := by decide +kernel
theorem turn_two (a v) : turn a v 2 = turn a v 1 := Equiv.ext fun i => by
  show (r a 2)^[(v (lay a 2 i)).val] i = (r a 1)^[(v (lay a 1 i)).val] i
  rw [(wing_two a i).2, show r a 2 = r a 1 from funext fun j => (wing_two a j).1]
theorem blk_two (bs) : blk bs 2 = blk bs 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [blk, Pi.mul_apply, Pi.mul_apply, ih]; congr 1; exact turn_two _ _

/-! ## Face turns make every even permutation of the edges and every even set of flips -/

/-- the wing permutations made by face turns that leave the corners alone -/
def EdgeGroup : Subgroup (Perm (Fin 24)) where
  carrier := {τ | ∃ k, FaceElt k ∧ k 0 = 1 ∧ k 1 = τ}
  one_mem' := ⟨1, FaceElt.one, rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨k, h1, h2, rfl⟩ ⟨k', h1', h2', rfl⟩
    exact ⟨k * k', h1.mul h1', by rw [Pi.mul_apply, h2, h2', one_mul], rfl⟩
  inv_mem' := by
    rintro _ ⟨k, h1, h2, rfl⟩
    exact ⟨k⁻¹, h1.inv, by rw [Pi.inv_apply, h2, inv_one], rfl⟩
theorem EdgeGroup.even {τ} (h : τ ∈ EdgeGroup) : Perm.sign τ = 1 := by
  obtain ⟨k, h1, -, rfl⟩ := h
  obtain ⟨α, ε, e, a1, a2, -, a4, -⟩ := h1.legal
  rw [e, map_mul, sign_of_comm a1 a2, a4, one_mul]

/-- face turn number `n < 18`: axis `n / 6`, layer 0 or 3, `n % 3 + 1` quarter turns -/
def faceLetter (n : ℕ) : Block :=
  ⟨⟨n / 6 % 3, Nat.mod_lt _ (by decide)⟩, if n / 3 % 2 = 0 then 0 else 3, if n / 3 % 2 = 0 then 0 else 3,
    ⟨(n % 3 + 1) % 4, Nat.mod_lt _ (by decide)⟩⟩
def fstep (c i n : ℕ) : ℕ := if layN (n / 6) c i = 3 * (n / 3 % 2) then rotK (n / 6) c (n % 3 + 1) i else i
def feval (w : List ℕ) (c i : ℕ) : ℕ := w.foldl (fstep c) i
theorem fstep_ok : ∀ n : Fin 18, ∀ c : Fin 2, ∀ i : Fin 24,
    ((faceLetter n).perm (c.castLE (by decide)) i).val = fstep c i n := by decide +kernel
theorem faceLetter_face : ∀ n : Fin 18, IsFace (faceLetter n) := by unfold IsFace; decide
theorem feval_ok (w : List ℕ) (h : ∀ n ∈ w, n < 18) (c : Fin 2) (i : Fin 24) :
    (blk (w.map faceLetter) (c.castLE (by decide)) i).val = feval w c i := by
  induction w generalizing i with
  | nil => rfl
  | cons n w ih =>
    show (blk (w.map faceLetter) (c.castLE (by decide)) ((faceLetter n).perm (c.castLE (by decide)) i)).val = _
    rw [ih (fun m hm => h m (by simp [hm])), fstep_ok ⟨n, h n (by simp)⟩ c i]; rfl

/-- the flip of edge `j` -/
def fl (j : Fin 12) : Perm (Fin 24) := swap (lo j) (mate (lo j))

theorem cycle_words_ok : ∀ x : Fin 12, 2 ≤ x.val → (∀ n ∈ cycleWords.getD (x - 2) [], n < 18) ∧
    ∀ i : Fin 24, feval (cycleWords.getD (x - 2) []) 0 i = i ∧
      feval (cycleWords.getD (x - 2) []) 1 i = (lift (swap 0 x * swap 0 1) i).val := by decide +kernel
theorem flip_words_ok : ∀ j : Fin 12, j ≠ 0 → (∀ n ∈ flipWords.getD (j - 1) [], n < 18) ∧
    ∀ i : Fin 24, feval (flipWords.getD (j - 1) []) 0 i = i ∧
      feval (flipWords.getD (j - 1) []) 1 i = ((fl 0 * fl j) i).val := by decide +kernel

theorem word_edge (w : List ℕ) (h : ∀ n ∈ w, n < 18) (τ : Perm (Fin 24))
    (hw : ∀ i : Fin 24, feval w 0 i = i ∧ feval w 1 i = (τ i).val) : τ ∈ EdgeGroup := by
  refine ⟨blk (w.map faceLetter), ⟨_, fun b hb => ?_, rfl⟩, Equiv.ext fun i => Fin.ext ?_, Equiv.ext fun i => Fin.ext ?_⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hb; exact faceLetter_face ⟨n, h n hn⟩
  · exact (feval_ok w h 0 i).trans (hw i).1
  · exact (feval_ok w h 1 i).trans (hw i).2

theorem lift_mem {σ : Perm (Fin 12)} (h : Perm.sign σ = 1) : lift σ ∈ EdgeGroup := by
  refine alt_le12 (EdgeGroup.comap lift) (fun x hx => ?_) (Perm.mem_alternatingGroup.2 h)
  obtain ⟨h1, h2⟩ := cycle_words_ok x hx
  exact word_edge _ h1 _ h2
theorem fl_mem (j) : fl 0 * fl j ∈ EdgeGroup := by
  by_cases h : j = 0
  · subst h; unfold fl; rw [swap_mul_self]; exact EdgeGroup.one_mem
  · obtain ⟨h1, h2⟩ := flip_words_ok j h
    exact word_edge _ h1 _ h2
theorem fl_flip : ∀ j, Flip (fl j) := by unfold Flip; decide +kernel
theorem fl_lo : ∀ j k, fl j (lo k) = if k = j then mate (lo k) else lo k := by decide +kernel
theorem sign_fl (j) : Perm.sign (fl j) = -1 := Perm.sign_swap fun e => mateFun_ne _ e.symm

theorem flip_mem_or (n : ℕ) : ∀ ε, Flip ε → (Finset.univ.filter fun j => ε (lo j) ≠ lo j).card = n →
    ε ∈ EdgeGroup ∨ fl 0 * ε ∈ EdgeGroup := by
  induction n with
  | zero =>
    intro ε h hn
    left
    have h0 : ∀ j, ε (lo j) = lo j := fun j => by
      by_contra hj
      have := Finset.card_eq_zero.1 hn
      exact absurd (this ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) (Finset.notMem_empty j)
    have : ε = 1 := Equiv.ext fun i => by
      cases hi : low i
      · rw [← lo_ed' i hi, h.comm, h0]; rfl
      · rw [← lo_ed i hi, h0]; rfl
    rw [this]; exact EdgeGroup.one_mem
  | succ n ih =>
    intro ε h hn
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (by rw [hn]; exact Nat.succ_pos n)
    have hj' := (Finset.mem_filter.1 hj).2
    have hjm : ε (lo j) = mate (lo j) := (h (lo j)).resolve_left hj'
    have hs : (Finset.univ.filter fun k => (fl j * ε) (lo k) ≠ lo k) =
        (Finset.univ.filter fun k => ε (lo k) ≠ lo k).erase j := by
      ext k
      have key : (fl j * ε) (lo k) ≠ lo k ↔ k ≠ j ∧ ε (lo k) ≠ lo k := by
        rw [Perm.mul_apply]
        by_cases hk : k = j
        · subst hk
          have : fl k (ε (lo k)) = lo k := by rw [hjm, (fl_flip k).comm, fl_lo, ite_eq_left rfl, mate_mate']
          exact ⟨fun h => absurd this h, fun h => absurd rfl h.1⟩
        · have : fl j (ε (lo k)) = ε (lo k) := by
            rcases h (lo k) with e | e <;> rw [e]
            · rw [fl_lo, ite_eq_right hk]
            · rw [(fl_flip j).comm, fl_lo, ite_eq_right hk]
          rw [this]; exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, key]
      exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
    have hc : (Finset.univ.filter fun k => (fl j * ε) (lo k) ≠ lo k).card = n := by
      rw [hs, Finset.card_erase_of_mem hj, hn]; rfl
    have hjj : fl j * (fl j * ε) = ε := by rw [← mul_assoc, (fl_flip j).mul_self, one_mul]
    rcases ih _ ((fl_flip j).mul h) hc with h1 | h1
    · right
      have := EdgeGroup.mul_mem (fl_mem j) h1
      rwa [mul_assoc, hjj] at this
    · left
      have := EdgeGroup.mul_mem (EdgeGroup.inv_mem (fl_mem j)) h1
      have e : (fl 0 * fl j)⁻¹ * (fl 0 * (fl j * ε)) = ε := by
        rw [mul_inv_rev, (fl_flip 0).inv, (fl_flip j).inv, mul_assoc, ← mul_assoc (fl 0) (fl 0),
          (fl_flip 0).mul_self, one_mul, hjj]
      rwa [e] at this
theorem flip_mem {ε} (h : Flip ε) (hs : Perm.sign ε = 1) : ε ∈ EdgeGroup := by
  rcases flip_mem_or _ ε h rfl with h1 | h1
  · exact h1
  · have := EdgeGroup.even h1
    rw [map_mul, sign_fl, hs] at this
    exact absurd this (by decide)

/-! ## The theorem -/

/-- **A paired cube with solved centres is a 3x3x3 cube.**  Let the wings of `g` be moved edge by edge, an even number
of edges flipped, and the permutation of the edges have the sign of the corner permutation; let the corners be where
face turns can bring them, and let the centres be solved.  Then `g` is a position that face turns make from the solved
cube. -/
theorem paired_is_face {g : Gam} (h2 : g 2 = g 1) (h0 : ∃ f, FaceElt f ∧ f 0 = g 0) (hc : colours g = face 3)
    (hl : Legal g) : ∃ fs : List Block, (∀ b ∈ fs, IsFace b) ∧ act g start = applyAll fs start := by
  obtain ⟨f, hf, f0⟩ := h0
  obtain ⟨α, ε, e1, a1, a2, a3, a4, a5⟩ := hl
  obtain ⟨α', ε', e1', b1, b2, b3, b4, b5⟩ := hf.legal
  have hβ : LowPres (α'⁻¹ * α) := b1.inv.mul a1
  have hβc : ∀ i, (α'⁻¹ * α) (mate i) = mate ((α'⁻¹ * α) i) := fun i => by
    simp only [Perm.mul_apply, a2, comm_inv b2]
  obtain ⟨σ, hσ⟩ := exists_lift hβ hβc
  have hs : Perm.sign σ = 1 := by
    rw [← lowSign_lift, ← hσ, lowSign_mul b1.inv a1, lowSign_inv b1, a5, b5, f0]
    exact Int.units_mul_self _
  have hτ : (f 1)⁻¹ * g 1 ∈ EdgeGroup := by
    have e : (f 1)⁻¹ * g 1 = ε'⁻¹ * (α'⁻¹ * α) * ε := by rw [e1, e1']; group
    rw [e, b3.inv, hσ]
    exact EdgeGroup.mul_mem (EdgeGroup.mul_mem (flip_mem b3 b4) (lift_mem hs)) (flip_mem a3 a4)
  obtain ⟨k, hk, k0, k1⟩ := hτ
  obtain ⟨fs, hfs, efs⟩ := hf.mul hk
  refine ⟨fs, hfs, ?_⟩
  have c0 : (f * k) 0 = g 0 := by rw [Pi.mul_apply, k0, mul_one, f0]
  have c1 : (f * k) 1 = g 1 := by rw [Pi.mul_apply, k1]; group
  have c2 : (f * k) 2 = g 2 := by rw [efs, blk_two, ← efs, c1, h2]
  rw [applyAll_blk, ← efs]
  funext c i
  show face c ((g c)⁻¹ i) = face c (((f * k) c)⁻¹ i)
  match c with
  | 0 => rw [c0]
  | 1 => rw [c1]
  | 2 => rw [c2]
  | 3 =>
    have := (hf.mul hk).centres (((f * k) 3)⁻¹ i)
    rw [show (f * k) 3 (((f * k) 3)⁻¹ i) = i from ((f * k) 3).apply_symm_apply i] at this
    rw [← this]; exact congrFun hc i

end Cube4
