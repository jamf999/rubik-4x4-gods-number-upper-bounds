import UpperBounds.Stages
import UpperBounds.Up4Data

/-! # The tables of the search programs are this cube

The search programs include `programs/upper/up4.h`, a header with the 63 block turns of at most two layers, the 48
symmetries of the cube, and a few lists.  `Up4Data.lean` holds the same numbers.  This file proves that they describe
the cube model of `GodsNumber/Model.lean`, with other numbers for the places: `toC` for corner stickers and centres,
`toW` for wings.  It also proves that the move sets and the patterns that the programs use are those of
`UpperBounds/Stages.lean`.  Everything is a finite check by the kernel. -/
namespace Cube4
open Equiv

def upEntry (T n i : ℕ) : ℕ := (T >>> (5 * (24 * n + i))) % 32
/-- the place in the model of the corner sticker, or centre, number `i` of the programs -/
def toC (i : ℕ) : Fin 24 := [0, 1, 2, 3, 20, 21, 22, 23, 4, 5, 12, 13, 10, 11, 18, 19, 6, 8, 14, 16, 7, 9, 15, 17].getD i 0
/-- the place in the model of the wing number `i` of the programs -/
def toW (i : ℕ) : Fin 24 := [0, 4, 5, 1, 2, 6, 7, 3, 8, 9, 10, 11, 13, 12, 15, 14, 16, 20, 21, 17, 18, 22, 23, 19].getD i 0
theorem toC_onto : ∀ j, ∃ i : Fin 24, toC i = j := by decide +kernel
theorem toW_onto : ∀ j, ∃ i : Fin 24, toW i = j := by decide +kernel

/-- move number `m` of the programs: 3 axes, 7 blocks of one or two adjacent layers, 3 angles -/
def upMove (m : Fin 63) : Block :=
  let b := (upMv >>> (8 * m.val)) % 256
  ⟨⟨b % 4 % 3, Nat.mod_lt _ (by decide)⟩, ⟨b / 4 % 4, Nat.mod_lt _ (by decide)⟩, ⟨b / 16 % 4, Nat.mod_lt _ (by decide)⟩,
    ⟨b / 64 % 4, Nat.mod_lt _ (by decide)⟩⟩
/-- **The 63 moves of the programs are block turns of the model**: 4,536 table entries -/
theorem up4_moves : ∀ m : Fin 63, ∀ i : Fin 24, (upMove m).perm 0 (toC i) = toC (upEntry upCT m i) ∧
    (upMove m).perm 1 (toW i) = toW (upEntry upWT m i) ∧ (upMove m).perm 3 (toC i) = toC (upEntry upXT m i) := by
  decide +kernel
/-- they are all the block turns of one layer or of two adjacent layers -/
theorem up4_all : ∀ a : Fin 3, ∀ lo hi t : Fin 4, lo ≤ hi → hi.val ≤ lo.val + 1 → t ≠ 0 →
    ∃ m : Fin 63, (upMove m).axis = a ∧ (upMove m).lo = lo ∧ (upMove m).hi = hi ∧ (upMove m).t = t := by decide +kernel
/-- a block of three layers is a single layer up to a rotation of the whole cube -/
theorem three_layers : ∀ t l : Fin 4, (if (0 : Fin 4) ≤ l ∧ l ≤ 2 then t else 0) = t + (if l = 3 then -t else 0) ∧
    (if (1 : Fin 4) ≤ l ∧ l ≤ 3 then t else 0) = t + (if l = 0 then -t else 0) := by decide

theorem up4_class : ∀ i : Fin 24, (upClass >>> i.val) % 2 = if low (toW i) then 0 else 1 := by decide +kernel
theorem up4_partner : ∀ i : Fin 24, toW (upEntry upPartner 0 i) = mate (toW i) := by decide +kernel
theorem up4_face : ∀ i : Fin 24, (face 3 (toC i)).val = (upFace >>> (3 * i.val)) % 8 := by decide +kernel

/-- the program's test for the 29 moves of merged stage 3 (`H2` in `merged_stage3.cpp`) -/
def upH2 (b : Block) : Bool := b.t == 2 || (b.lo == b.hi && (b.lo == 0 || b.lo == 3) && b.axis != 2)
def upTurn (m : Fin 63) : Turn := ((upMove m).axis, (upMove m).vec)
def upOuter (b : Block) : Bool := b.lo == 0 || b.hi == 3
def upSingle (b : Block) : Bool := b.lo == b.hi
/-- the 29 moves and the four compounds are `T33` -/
theorem up4_T33 : ∀ m, upH2 (upMove m) = true → upTurn m ∈ T33 := by decide +kernel
theorem up4_T33' : ∀ t ∈ T33, t ∈ compounds 0 ++ compounds 1 ∨ ∃ m, upH2 (upMove m) = true ∧ upTurn m = t := by
  decide +kernel
/-- those of the 29 moves that OBTM and SSTM count as one move are `T20o` and `T20s` -/
theorem up4_T20o : ∀ m, (upH2 (upMove m) && upOuter (upMove m)) = true → upTurn m ∈ T20o := by decide +kernel
theorem up4_T20o' : ∀ t ∈ T20o, ∃ m, (upH2 (upMove m) && upOuter (upMove m)) = true ∧ upTurn m = t := by decide +kernel
theorem up4_T20s : ∀ m, (upH2 (upMove m) && upSingle (upMove m)) = true → upTurn m ∈ T20s := by decide +kernel
theorem up4_T20s' : ∀ t ∈ T20s, ∃ m, (upH2 (upMove m) && upSingle (upMove m)) = true ∧ upTurn m = t := by decide +kernel
/-- stage 2: all turns about B-F are added -/
def upS2 (b : Block) : Bool := upH2 b || b.axis == 2
theorem up4_T47 : ∀ m, upS2 (upMove m) = true → upTurn m ∈ T47 := by decide +kernel
theorem up4_T47' : ∀ t ∈ T47, t ∈ compounds 0 ++ compounds 1 ∨ ∃ m, upS2 (upMove m) = true ∧ upTurn m = t := by
  decide +kernel
theorem up4_T28s : ∀ m, (upS2 (upMove m) && upSingle (upMove m)) = true → upTurn m ∈ T28s := by decide +kernel
theorem up4_T28s' : ∀ t ∈ T28s, ∃ m, (upS2 (upMove m) && upSingle (upMove m)) = true ∧ upTurn m = t := by decide +kernel
theorem set_sizes : T33.length = 33 ∧ T33.Nodup ∧ T47.length = 47 ∧ T47.Nodup ∧ T28s.length = 28 ∧ T28s.Nodup ∧
    T20o.length = 20 ∧ T20o.Nodup ∧ T20s.length = 20 ∧ T20s.Nodup := by decide +kernel

/-- the 12 patterns as the programs store them: bit `k` is the centre place number `16 + k` -/
def upP12 : List ℕ := [0x0f, 0x33, 0x3c, 0x55, 0x5a, 0x66, 0x99, 0xa5, 0xaa, 0xc3, 0xcc, 0xf0]
def inPattern (α β γ ε : Bool) (i : Fin 24) : Bool := ((α && bitX i) ^^ (β && bitY i) ^^ (γ && bitZ i)) == ε
/-- **`InP12` describes these 12 patterns.** -/
theorem up4_patterns : (∀ α β γ ε : Bool, (α, β, γ) ≠ (false, false, false) → (α, β, γ) ≠ (true, true, true) →
      ∃ F ∈ upP12, ∀ k : Fin 8, F.testBit k = inPattern α β γ ε (toC (16 + k))) ∧
    ∀ F ∈ upP12, ∃ α β γ ε : Bool, (α, β, γ) ≠ (false, false, false) ∧ (α, β, γ) ≠ (true, true, true) ∧
      ∀ k : Fin 8, F.testBit k = inPattern α β γ ε (toC (16 + k)) := by decide +kernel
theorem up4_fb : ∀ i : Fin 24, axisOf (face 3 (toC i)) = 2 ↔ 16 ≤ i.val := by decide +kernel

end Cube4
