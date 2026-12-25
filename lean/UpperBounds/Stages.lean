import UpperBounds.Moves

/-! # The stages of the solution

Definitions only: everything that the computational axioms in `UpperBounds/Axioms.lean` speak about.
`UpperBounds/Tables.lean` checks these definitions against the tables of the programs.

A position is an element `g : Gam`.  Its wings are described by `g 1` (the wing with home place `i` lies on the
place `g 1 i`), its centres by the colours `colours g`. -/
namespace Cube4
open Equiv

/-! ## Wing places -/

def mateT : ℕ := 812047771297665043069820172023076036
/-- the other wing place of the same edge of the cube (geometric description: `mate_spec`) -/
def mateFun (i : Fin 24) : Fin 24 := ⟨(mateT >>> (5 * i.val)) % 32 % 24, Nat.mod_lt _ (by decide)⟩
theorem mate_mate : ∀ i, mateFun (mateFun i) = i := by decide +kernel
/-- the other wing place of the same edge, as a permutation of the 24 wing places -/
def mate : Perm (Fin 24) := ⟨mateFun, mateFun, mate_mate, mate_mate⟩
/-- a place and its mate agree in the two coordinates that belong to outer layers; the third one is mirrored -/
theorem mate_spec : ∀ (i : Fin 24) (a : Fin 3), lay a 1 (mate i) =
    if lay a 1 i = 0 ∨ lay a 1 i = 3 then lay a 1 i else Fin.rev (lay a 1 i) := by decide +kernel

/-- the 12 LOW wing places.  Count the axes along which the place lies in the layers 0 and 1, and add one if the
place lies in an inner layer along the axis B-F: LOW means that the result is even.  The other 12 places are HIGH. -/
def low (i : Fin 24) : Bool :=
  ((if lay 0 1 i ≤ 1 then 1 else 0) + (if lay 1 1 i ≤ 1 then 1 else 0) + (if lay 2 1 i ≤ 1 then 1 else 0)
    + (if lay 2 1 i = 1 ∨ lay 2 1 i = 2 then 1 else 0)) % 2 == 0

/-- `M` is a pairing of the 24 wing places (a perfect matching): it tells where the partner of each wing is -/
def Pairing (M : Perm (Fin 24)) : Prop := (∀ i, M (M i) = i) ∧ ∀ i, M i ≠ i

/-! ## Centres -/

/-- a colour for each of the 24 centre places; the colours are the six faces 0 = L, 1 = R, 2 = D, 3 = U, 4 = B, 5 = F -/
abbrev Colours := Fin 24 → Fin 6
/-- the centre colours of a position -/
def colours (g : Gam) : Colours := fun i => face 3 ((g 3)⁻¹ i)
/-- the centre colours after `m` -/
def moveC (m : Gam) (c : Colours) : Colours := fun i => c ((m 3)⁻¹ i)
/-- every colour occurs four times -/
def Balanced (c : Colours) : Prop := ∀ k, (Finset.univ.filter fun i => c i = k).card = 4
/-- the axis of a face, and the pair of opposite colours that a colour belongs to: 0 = L/R, 1 = D/U, 2 = B/F -/
def axisOf (k : Fin 6) : Fin 3 := ⟨k.val / 2, by omega⟩
/-- the first colour of a pair: L, D or B -/
def first (P : Fin 3) : Fin 6 := ⟨2 * P.val, by omega⟩
/-- the pair `P` of opposite colours fills the two faces on the axis `X` -/
def OnAxis (c : Colours) (P X : Fin 3) : Prop := ∀ i, axisOf (c i) = P ↔ axisOf (face 3 i) = X

/-- the three bits of a centre place on the faces B and F: right or left, up or down, F or B -/
def bitX (i : Fin 24) : Bool := lay 0 3 i == 2
def bitY (i : Fin 24) : Bool := lay 1 3 i == 2
def bitZ (i : Fin 24) : Bool := face 3 i == 5
/-- **The 12 patterns.**  On the eight places of B and F, the places with the first colour of the pair `P` are
those where `α x + β y + γ z = ε` modulo 2, with `(α, β, γ)` different from `(0,0,0)` and `(1,1,1)`. -/
def InP12 (c : Colours) (P : Fin 3) : Prop :=
  ∃ α β γ ε : Bool, (α, β, γ) ≠ (false, false, false) ∧ (α, β, γ) ≠ (true, true, true) ∧
    ∀ i, axisOf (face 3 i) = 2 → (c i = first P ↔ ((α && bitX i) ^^ (β && bitY i) ^^ (γ && bitZ i)) = ε)

/-! ## Stages 1 and 2 -/

/-- all three pairs of opposite colours are on axes, the special pair `P` on B-F in one of the 12 patterns, and
the sign `p` of the wing permutation is `1` -/
def Target (P : Fin 3) (c : Colours) (p : ℤˣ) : Prop :=
  OnAxis c P 2 ∧ (∀ Q, ∃ X, OnAxis c Q X) ∧ InP12 c P ∧ p = 1
/-- the goal of stage 2.  `φ` tells where the wings are, under names of our choice: the 12 wings that are called
low have to fill the LOW places, or the HIGH places -/
def Goal2 (P : Fin 3) (φ : Perm (Fin 24)) (c : Colours) : Prop :=
  ((∀ i, low (φ i) = low i) ∨ (∀ i, low (φ i) = !low i)) ∧ Target P c (Perm.sign φ)

/-- At most `n` turns from `T`, and a rotation of the whole cube, lead from the centre colours `c` and the wing
sign `p` to a state with the property `goal`. -/
def Reach1 (T : Turn → Prop) (n : ℕ) (goal : Colours → ℤˣ → Prop) (c : Colours) (p : ℤˣ) : Prop :=
  ∃ w, Word T n w ∧ ∃ ρ, Rot ρ ∧ goal (moveC (ρ * run w) c) (Perm.sign ((ρ * run w) 1) * p)

/-- **`(c, p)` is good for `n` turns from `T`**: however the wings are paired, one of the legal ways to name them
leads to the goal of stage 2 in at most `n` turns.  A naming `φ` is legal for the pairing `M` if it gives the two
names of an edge to the two wings of a pair, and has the sign `p` of the wing permutation. -/
def Good (T : Turn → Prop) (n : ℕ) (P : Fin 3) (c : Colours) (p : ℤˣ) : Prop :=
  ∀ M, Pairing M → ∃ φ : Perm (Fin 24), φ * mate * φ⁻¹ = M ∧ Perm.sign φ = p ∧
    ∃ w, Word T n w ∧ ∃ ρ, Rot ρ ∧ Goal2 P ((ρ * run w) 1 * φ) (moveC (ρ * run w) c)

/-! ## Stage 3 -/

/-- `M` pairs LOW places with HIGH places, and as a map from the 12 LOW to the 12 HIGH places it is even
(compared with the solved cube) -/
def EvenPairing (M : Perm (Fin 24)) : Prop :=
  ∃ φ : Perm (Fin 24), (∀ i, low (φ i) = low i) ∧ Perm.sign φ = 1 ∧ M = φ * mate * φ⁻¹
/-- a start of merged stage 3 -/
def Start3 (M : Perm (Fin 24)) (c : Colours) : Prop :=
  EvenPairing M ∧ Balanced c ∧ (∀ P, OnAxis c P P) ∧ InP12 c 2
/-- a goal of merged stage 3: the wings are paired, the last sign is `1`, and the centres are solved, up to a half
turn of the whole cube -/
def Goal3 (M : Perm (Fin 24)) (c : Colours) (b : ℤˣ) : Prop :=
  M = mate ∧ b = 1 ∧ (c = face 3 ∨ ∃ a, c = moveC (whole a 2) (face 3))
/-- the effect of a turn on the last sign: `-1` for each inner layer that makes a half turn -/
def chi (m : Turn) : ℤˣ := (if m.2 1 = 2 then -1 else 1) * (if m.2 2 = 2 then -1 else 1)
/-- at most `n` turns from `T` lead from the state `(M, c, b)` to a goal of merged stage 3 -/
def Near3 (T : Turn → Prop) (n : ℕ) (M : Perm (Fin 24)) (c : Colours) (b : ℤˣ) : Prop :=
  ∃ w, Word T n w ∧ Goal3 ((run w) 1 * M * ((run w) 1)⁻¹) (moveC (run w) c) ((w.map chi).prod * b)
/-- **Merged stage 3 needs at most `n` turns from `T`**, from every start and for both values of the last sign -/
def Stage3 (T : Turn → Prop) (n : ℕ) : Prop := ∀ M c b, Start3 M c → Near3 T n M c b

/-! ## The move sets of the stages -/

/-- half turns of the seven blocks of one or two adjacent layers -/
def halves (a : Fin 3) : List Turn :=
  [(a, ![2,0,0,0]), (a, ![0,2,0,0]), (a, ![0,0,2,0]), (a, ![0,0,0,2]), (a, ![2,2,0,0]), (a, ![0,2,2,0]), (a, ![0,0,2,2])]
/-- half turns of one layer; half turns of the four blocks with an outer layer -/
def halves1 (a : Fin 3) : List Turn := [(a, ![2,0,0,0]), (a, ![0,2,0,0]), (a, ![0,0,2,0]), (a, ![0,0,0,2])]
def halvesO (a : Fin 3) : List Turn := [(a, ![2,0,0,0]), (a, ![0,0,0,2]), (a, ![2,2,0,0]), (a, ![0,0,2,2])]
/-- quarter turns of the two outer layers -/
def quartersO (a : Fin 3) : List Turn := [(a, ![1,0,0,0]), (a, ![3,0,0,0]), (a, ![0,0,0,1]), (a, ![0,0,0,3])]
/-- quarter turns of the inner layers, and of the blocks of two layers -/
def quartersI (a : Fin 3) : List Turn := [(a, ![0,1,0,0]), (a, ![0,3,0,0]), (a, ![0,0,1,0]), (a, ![0,0,3,0])]
def quarters2 (a : Fin 3) : List Turn :=
  [(a, ![1,1,0,0]), (a, ![3,3,0,0]), (a, ![0,1,1,0]), (a, ![0,3,3,0]), (a, ![0,0,1,1]), (a, ![0,0,3,3])]
/-- the compound moves R L' and L R' (axis 0), U D' and D U' (axis 1): the outer layers turn together -/
def compounds (a : Fin 3) : List Turn := [(a, ![1,0,0,1]), (a, ![3,0,0,3])]

/-- the 33 moves of merged stage 3 in BTM -/
def T33 : List Turn := halves 0 ++ halves 1 ++ halves 2 ++ quartersO 0 ++ quartersO 1 ++ compounds 0 ++ compounds 1
/-- the 20 moves of merged stage 3 in OBTM, and in SSTM -/
def T20o : List Turn := halvesO 0 ++ halvesO 1 ++ halvesO 2 ++ quartersO 0 ++ quartersO 1
def T20s : List Turn := halves1 0 ++ halves1 1 ++ halves1 2 ++ quartersO 0 ++ quartersO 1
/-- the 47 moves of stage 2 in BTM: all turns about B-F and the 26 moves of `T33` about the other two axes -/
def T47 : List Turn := T33 ++ quartersO 2 ++ quartersI 2 ++ quarters2 2
/-- the 28 moves of stage 2 in SSTM -/
def T28s : List Turn := T20s ++ quartersO 2 ++ quartersI 2

end Cube4
