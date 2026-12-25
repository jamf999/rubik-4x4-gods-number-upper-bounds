import GodsNumber.Main

/-! # Moves, words of turns, and turning the cube in the hand

The cube model, the group `Gam`, blocks, states and `Solved` come from the lower-bound project
(`GodsNumber/Model.lean`), rotations of the whole cube from `GodsNumber/Upper.lean`, and `Reachable` from
`GodsNumber/Main.lean`.  This file adds the moves of the three metrics and proves that a rotation of the whole
cube costs nothing, so that the lengths of the stages of a solution add up (`solvable_run`). -/
namespace Cube4
open Equiv

/-! ## The moves of the three metrics -/

/-- block turns: at most three adjacent layers are turned together, by 90, 180 or 270 degrees -/
def IsBTM (b : Block) : Prop := b.lo ≤ b.hi ∧ ¬(b.lo = 0 ∧ b.hi = 3) ∧ b.t ≠ 0
/-- single-slice turns: one layer is turned -/
def IsSSTM (b : Block) : Prop := b.lo = b.hi ∧ b.t ≠ 0
/-- outer-block turns: the turned block contains an outer layer -/
def IsOBTM (b : Block) : Prop := b.lo ≤ b.hi ∧ (b.lo = 0 ∨ b.hi = 3) ∧ ¬(b.lo = 0 ∧ b.hi = 3) ∧ b.t ≠ 0
/-- the 18 face turns: one outer layer is turned -/
def IsFace (b : Block) : Prop := b.lo = b.hi ∧ (b.lo = 0 ∨ b.hi = 3) ∧ b.t ≠ 0

/-- `s` can be solved with at most `n` of the moves `ok` -/
def SolvableIn (ok : Block → Prop) (n : ℕ) (s : State) : Prop :=
  ∃ sol : List Block, (∀ b ∈ sol, ok b) ∧ sol.length ≤ n ∧ Solved (applyAll sol s)

/-- God's number for the moves `ok`: the least `n` such that every reachable position is solved in `n` moves -/
noncomputable def godsNumber (ok : Block → Prop) : ℕ := sInf {n | ∀ s, Reachable s → SolvableIn ok n s}

theorem SolvableIn.mono {ok n m s} (h : SolvableIn ok n s) (hnm : n ≤ m) : SolvableIn ok m s :=
  let ⟨sol, h1, h2, h3⟩ := h; ⟨sol, h1, h2.trans hnm, h3⟩
theorem SolvableIn.weaken {ok ok' : Block → Prop} {n s} (h : SolvableIn ok n s) (hok : ∀ b, ok b → ok' b) :
    SolvableIn ok' n s :=
  let ⟨sol, h1, h2, h3⟩ := h; ⟨sol, fun b hb => hok b (h1 b hb), h2, h3⟩

theorem IsFace.btm {b : Block} (h : IsFace b) : IsBTM b := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1.le, fun h => absurd (h.1.symm.trans (h1.trans h.2)) (by decide), h3⟩
theorem IsFace.sstm {b : Block} (h : IsFace b) : IsSSTM b := ⟨h.1, h.2.2⟩
theorem IsFace.obtm {b : Block} (h : IsFace b) : IsOBTM b := ⟨h.btm.1, h.2.1, h.btm.2⟩

/-! ## Words of turns -/

/-- a turn about one axis: layer `l` along the axis `m.1` is turned by `m.2 l` quarter turns -/
abbrev Turn := Fin 3 × (Fin 4 → Fin 4)
/-- how a turn moves the stickers -/
def Turn.gam (m : Turn) : Gam := turn m.1 m.2
/-- the turns of a list, made one after the other from left to right -/
def run : List Turn → Gam
  | [] => 1
  | m :: w => run w * m.gam
/-- `w` consists of at most `n` turns from the set `T` -/
def Word (T : Turn → Prop) (n : ℕ) (w : List Turn) : Prop := (∀ m ∈ w, T m) ∧ w.length ≤ n
/-- the moves `ok`, as turns -/
def MovesOf (ok : Block → Prop) : Turn → Prop := fun m => ∃ b : Block, ok b ∧ m = (b.axis, b.vec)
/-- `m` is one of the moves `ok`, followed by a rotation of the whole cube about the same axis -/
def OneMove (ok : Block → Prop) (m : Turn) : Prop :=
  ∃ b : Block, ok b ∧ ∃ k : Fin 4, m = (b.axis, fun l => k + b.vec l)

theorem MovesOf.oneMove {ok m} (h : MovesOf ok m) : OneMove ok m := by
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨b, hb, 0, by simp⟩

theorem run_append (u w : List Turn) : run (u ++ w) = run w * run u := by
  induction u with
  | nil => simp [run]
  | cons m u ih => simp [run, ih, mul_assoc]
theorem Word.append {T : Turn → Prop} {n m u w} (hu : Word T n u) (hw : Word T m w) : Word T (n + m) (u ++ w) :=
  ⟨fun x hx => (List.mem_append.1 hx).elim (hu.1 x) (hw.1 x), by
    rw [List.length_append]; exact Nat.add_le_add hu.2 hw.2⟩
theorem Word.weaken {T T' : Turn → Prop} {n w} (h : Word T n w) (hT : ∀ m, T m → T' m) : Word T' n w :=
  ⟨fun m hm => hT m (h.1 m hm), h.2⟩

/-! ## Rotations of the whole cube are free -/

theorem Rot.whole (a k) : Rot (whole a k) := by simpa using Rot.one.whole_mul a k
theorem Rot.mul {ρ σ} (h : Rot ρ) (h' : Rot σ) : Rot (ρ * σ) := by
  induction h with
  | one => rwa [one_mul]
  | step b ρ _ ih => rw [mul_assoc]; exact Rot.step _ _ ih
theorem whole_inv (a k) : (Cube4.whole a k)⁻¹ = Cube4.whole a (-k) := (turn_neg a fun _ => k).symm
theorem Rot.inv {ρ} (h : Rot ρ) : Rot ρ⁻¹ := by
  induction h with
  | one => rw [inv_one]; exact Rot.one
  | step b ρ _ ih => rw [mul_inv_rev, whole_inv]; exact ih.mul (Rot.whole _ _)

/-- the block `b`, seen after a rotation that takes its axis to `a` (and turns the axis around if `f`) -/
def Block.regrip (b : Block) (a : Fin 3) (f : Bool) : Block :=
  if f then ⟨a, Fin.rev b.hi, Fin.rev b.lo, -b.t⟩ else ⟨a, b.lo, b.hi, b.t⟩
theorem flip_block : ∀ lo hi t l : Fin 4, (if Fin.rev hi ≤ l ∧ l ≤ Fin.rev lo then -t else 0) =
    -(if lo ≤ Fin.rev l ∧ Fin.rev l ≤ hi then t else 0) := by decide
theorem Block.regrip_perm (b : Block) (a f) : (b.regrip a f).perm = turn a (flip f b.vec) := by
  cases f
  · rfl
  · unfold Block.perm; congr 1; funext l; exact flip_block _ _ _ _

/-- the set of moves is the same however the cube is held -/
def Regrip (ok : Block → Prop) : Prop := ∀ (b : Block) (a : Fin 3) (f : Bool), ok b → ok (b.regrip a f)

theorem regrip_btm : Regrip IsBTM := by
  have h : ∀ lo hi t : Fin 4, lo ≤ hi ∧ ¬(lo = 0 ∧ hi = 3) ∧ t ≠ 0 →
    Fin.rev hi ≤ Fin.rev lo ∧ ¬(Fin.rev hi = 0 ∧ Fin.rev lo = 3) ∧ -t ≠ 0 := by decide
  intro b a f hb; cases f
  · exact hb
  · exact h _ _ _ hb
theorem regrip_sstm : Regrip IsSSTM := by
  have h : ∀ lo hi t : Fin 4, lo = hi ∧ t ≠ 0 → Fin.rev hi = Fin.rev lo ∧ -t ≠ 0 := by decide
  intro b a f hb; cases f
  · exact hb
  · exact h _ _ _ hb
theorem regrip_obtm : Regrip IsOBTM := by
  have h : ∀ lo hi t : Fin 4, lo ≤ hi ∧ (lo = 0 ∨ hi = 3) ∧ ¬(lo = 0 ∧ hi = 3) ∧ t ≠ 0 →
    Fin.rev hi ≤ Fin.rev lo ∧ (Fin.rev hi = 0 ∨ Fin.rev lo = 3) ∧ ¬(Fin.rev hi = 0 ∧ Fin.rev lo = 3) ∧
      -t ≠ 0 := by decide
  intro b a f hb; cases f
  · exact hb
  · exact h _ _ _ hb

/-- the blocks of a list as one group element, the first block acting first -/
def blk : List Block → Gam
  | [] => 1
  | b :: bs => blk bs * b.perm
theorem applyAll_blk (bs : List Block) (s : State) : applyAll bs s = act (blk bs) s := by
  induction bs generalizing s with
  | nil => simp [applyAll, blk, act_one]
  | cons b bs ih =>
    have : applyAll (b :: bs) s = applyAll bs (act b.perm s) := rfl
    rw [this, ih, blk, act_mul]

/-- a list of moves seen after a rotation of the whole cube is again a list of moves -/
theorem blk_regrip {ok} (hok : Regrip ok) {ρ} (h : Rot ρ) (bs : List Block) (hb : ∀ b ∈ bs, ok b) :
    ∃ bs' : List Block, (∀ b ∈ bs', ok b) ∧ bs'.length = bs.length ∧ blk bs * ρ = ρ * blk bs' := by
  induction bs with
  | nil => exact ⟨[], by simp, rfl, by simp [blk]⟩
  | cons b bs ih =>
    obtain ⟨bs', h1, h2, h3⟩ := ih fun x hx => hb x (by simp [hx])
    obtain ⟨a, f, hc⟩ := h.inv.conj b.axis
    refine ⟨b.regrip a f :: bs', ?_, by simp [h2], ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hok b a f (hb b (by simp))
      · exact h1 x hx
    · have h4 : b.perm * ρ = ρ * (b.regrip a f).perm := by
        have := hc b.vec
        rw [Block.regrip_perm, Block.perm]
        calc turn b.axis b.vec * ρ = ρ * (ρ⁻¹ * turn b.axis b.vec) * ρ := by group
          _ = ρ * turn a (flip f b.vec) := by rw [this]; group
      rw [blk, blk, mul_assoc, h4, ← mul_assoc, h3, mul_assoc]

/-- **Turning the whole cube is free.** -/
theorem solvable_rot {ok} (hok : Regrip ok) {ρ} (h : Rot ρ) {n s} (hs : SolvableIn ok n (act ρ s)) :
    SolvableIn ok n s := by
  obtain ⟨sol, h1, h2, h3⟩ := hs
  obtain ⟨sol', h4, h5, h6⟩ := blk_regrip hok h sol h1
  refine ⟨sol', h4, h5.trans_le h2, ?_⟩
  rw [applyAll_blk, ← act_mul, h6, act_mul] at h3
  have := Solved.rot h.inv h3
  rwa [← act_mul, inv_mul_cancel, act_one, ← applyAll_blk] at this

/-- a turn that is one move up to a rotation costs one move -/
theorem solvable_turn {ok} (hok : Regrip ok) {m : Turn} (hm : OneMove ok m) {n s}
    (hs : SolvableIn ok n (act m.gam s)) : SolvableIn ok (n + 1) s := by
  obtain ⟨b, hb, k, rfl⟩ := hm
  have e : Turn.gam (b.axis, fun l => k + b.vec l) = whole b.axis k * b.perm := by
    unfold Turn.gam whole Block.perm; rw [← turn_add]; rfl
  rw [e, act_mul] at hs
  obtain ⟨sol, h1, h2, h3⟩ := solvable_rot hok (Rot.whole _ _) hs
  refine ⟨b :: sol, ?_, by simpa using h2, h3⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hb
  · exact h1 x hx

/-- **The lengths of the stages add up.**  If the turns of `w` lead from `s` to a position that is solved in `n`
moves, then `s` is solved in `w.length + n` moves. -/
theorem solvable_run {ok} (hok : Regrip ok) (w : List Turn) (hw : ∀ m ∈ w, OneMove ok m) {n s}
    (hs : SolvableIn ok n (act (run w) s)) : SolvableIn ok (w.length + n) s := by
  induction w generalizing s with
  | nil => simpa [run, act_one] using hs
  | cons m w ih =>
    rw [run, act_mul] at hs
    have := solvable_turn hok (hw m (by simp)) (ih (fun x hx => hw x (by simp [hx])) hs)
    exact this.mono (by simp only [List.length_cons]; omega)

/-! ## Renaming the colours by a rotation -/

/-- how the inverse quarter turn of the whole cube about the axis `b` renames the six faces -/
def faceTurn (b : Fin 3) (x : Fin 6) : Fin 6 :=
  match b with
  | 0 => ![0, 1, 5, 4, 2, 3] x
  | 1 => ![4, 5, 2, 3, 1, 0] x
  | 2 => ![3, 2, 0, 1, 4, 5] x
theorem faceTurn_inj : ∀ b x y, faceTurn b x = faceTurn b y → x = y := by decide
theorem face_whole : ∀ (b : Fin 3) (c : Fin 4) (i : Fin 24),
    face c (r b c (r b c (r b c i))) = faceTurn b (face c i) := by decide +kernel

/-- a rotation of the solved cube is the solved cube with its colours renamed -/
theorem Rot.recolour {ρ} (h : Rot ρ) : ∃ κ : Fin 6 → Fin 6, (∀ x y, κ x = κ y → x = y) ∧
    ∀ c i, face c ((ρ c)⁻¹ i) = κ (face c i) := by
  induction h with
  | one => exact ⟨id, fun _ _ h => h, fun c i => by simp⟩
  | step b ρ _ ih =>
    obtain ⟨κ, h1, h2⟩ := ih
    refine ⟨κ ∘ faceTurn b, fun x y e => faceTurn_inj b _ _ (h1 _ _ e), fun c i => ?_⟩
    have hi : (Cube4.whole b 1 c)⁻¹ i = r b c (r b c (r b c i)) := by
      have : (Cube4.whole b 1)⁻¹ = turn b (-fun _ => 1) := (turn_neg _ _).symm
      rw [← Pi.inv_apply, this]; rfl
    rw [Pi.mul_apply, mul_inv_rev, Perm.mul_apply, h2, hi, face_whole]; rfl

/-- **Which colours are called B, F, … does not matter**: a solution of the renamed position solves the position. -/
theorem solvable_rename {ok} {ρ} (h : Rot ρ) {n g} (hs : SolvableIn ok n (act (g * ρ) start)) :
    SolvableIn ok n (act g start) := by
  obtain ⟨sol, h1, h2, h3⟩ := hs
  obtain ⟨κ, k1, k2⟩ := h.recolour
  refine ⟨sol, h1, h2, ?_⟩
  rw [applyAll_blk, ← act_mul] at h3 ⊢
  intro c i c' i' e
  have := h3 c i c' i' e
  rw [← mul_assoc, act_mul] at this
  have k3 : ∀ c i, act (blk sol * g) (act ρ start) c i = κ (act (blk sol * g) start c i) := fun c i => by
    show face c ((ρ c)⁻¹ _) = κ (face c _); exact k2 c _
  rw [k3, k3] at this
  exact k1 _ _ this

end Cube4
