import CDComplexity.Local.Monomial

/-!
# Marked monomial indices

We group all positions of a step into a single block. A marked
position stores a smaller monomial index, and a letter specifies the
embedding back into the full space. At an unmarked position the two
spaces and the embedding are unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open Finset

structure Piece (b : ℕ) (X : Type) where
  Y : Type
  finite : Fintype Y
  pick : Fin b → Y ↪ X

attribute [instance] Piece.finite

structure Slice (a b : ℕ) where
  X : Type
  finite : Fintype X
  part : Fin a → Piece b X

attribute [instance] Slice.finite

variable {a b L d z t : ℕ} {X : Type}

def Piece.pass (b : ℕ) (X : Type) [Fintype X] : Piece b X where
  Y := X
  finite := inferInstance
  pick := fun _ => Function.Embedding.refl _

def Piece.step (b d : ℕ) : Piece b (Mon b (d+1)) where
  Y := Mon b d
  finite := inferInstanceAs (Fintype (Mon b d))
  pick := Mon.put d

def piece (d : ℕ) (m : Mask a) (s : Fin a) : Piece b (Mon b (d+1)) :=
  if s ∈ m.val then Piece.step b d else Piece.pass b _

namespace Slice
variable (B : Slice a b)

abbrev Full := Fin a → B.X
abbrev Sub := ∀ s, (B.part s).Y

def emb (κ : Code L a b) (i : Fin L) : B.Sub ↪ B.Full where
  toFun x s := (B.part s).pick (κ.letter i s) (x s)
  inj' _ _ h := funext fun s => ((B.part s).pick _).injective (congrFun h s)

def Good (z t : ℕ) : Prop :=
  ∃ m : Mask a, ∀ s ∈ m.val, z^t * Fintype.card (B.part s).Y ≤ Fintype.card B.X

theorem Good.mono {B : Slice a b} (h : B.Good z t) (hz : 1 ≤ z) {u : ℕ} (hu : u ≤ t) :
    B.Good z u := by
  obtain ⟨m,h⟩ := h
  exact ⟨m,fun s hs => (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hz hu)).trans (h s hs)⟩

def blank (a b : ℕ) : Slice a b where
  X := Unit
  finite := inferInstanceAs (Fintype Unit)
  part := fun _ => Piece.pass b Unit

theorem blank_good (a b z : ℕ) : (blank a b).Good z 0 := by
  refine ⟨⟨univ,by simp⟩,fun s _ => ?_⟩
  rw [pow_zero,one_mul]
  exact le_rfl

def mark (b d : ℕ) (m : Mask a) : Slice a b where
  X := Mon b (d+1)
  finite := inferInstanceAs (Fintype (Mon b (d+1)))
  part := piece d m

theorem mark_good (m : Mask a) (hb : (d+1)*z^t = b) : (mark b d m).Good z t := by
  refine ⟨m,fun s hs => ?_⟩
  change z^t * Fintype.card (piece (b := b) d m s).Y ≤ Fintype.card (Mon b (d+1))
  rw [piece,ite_eq_left hs]
  exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_eq (Mon.small hb)

end Slice

abbrev Block (a b d : ℕ) := Fin a → Mon b (d+1)

def raise (κ : Code L a b) (d : ℕ) (i : Fin L) : Block a b d ↪ Block a b (d+1) where
  toFun x s := Mon.put (d+1) (κ.letter i s) (x s)
  inj' _ _ h := funext fun s => (Mon.put _ _).injective (congrFun h s)

theorem piece_equal {κ : Code L a b} {i j : Fin L} {m : Mask a} (h : κ.matches i j m)
    (s : Fin a) (x y : Mon b (d+1)) :
    Mon.put (d+1) (κ.letter j s) x = Mon.put (d+1) (κ.letter i s) y ↔
    ∃ w, (piece (b := b) d m s).pick (κ.letter i s) w = x ∧
      (piece (b := b) d m s).pick (κ.letter j s) w = y := by
  have he : s ∈ m.val ↔ κ.letter i s ≠ κ.letter j s := by rw [←h.2];simp [diff]
  rw [piece]
  by_cases hs : s ∈ m.val
  · rw [ite_eq_left hs]
    exact Mon.exchange x y (he.mp hs)
  · rw [ite_eq_right hs,not_not.mp (he.not.mp hs),(Mon.put _ _).injective.eq_iff]
    change x = y ↔ ∃ w, w = x ∧ w = y
    simp

/-- The off-diagonal part of the word identity. -/
theorem raise_equal {κ : Code L a b} {i j : Fin L} {m : Mask a} (h : κ.matches i j m)
    (x y : Block a b d) :
    raise κ d j x = raise κ d i y ↔ ∃ w,
      (Slice.mark b d m).emb κ i w = x ∧ (Slice.mark b d m).emb κ j w = y := by
  constructor
  · intro he
    choose w hw hw' using fun s => (piece_equal h s (x s) (y s)).mp (congrFun he s)
    exact ⟨w,funext hw,funext hw'⟩
  · rintro ⟨w,rfl,rfl⟩
    exact funext fun s => (piece_equal h s _ _).mpr ⟨w s,rfl,rfl⟩

end CDComplexity.Local
