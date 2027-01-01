import CDComplexity.SmallPower.Code

/-!
# Marking an arbitrary set of differing positions

This uses the same monomial spaces, pieces, and slices as Local.Slice.
The set of active positions can now miss up to degree a rows.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (Piece Mon Slice Block diff)
open Finset

variable {a b L d z t : ℕ}

def piece (d : ℕ) (m : Mask a) (s : Fin a) : Piece b (Mon b (d+1)) :=
  if s ∈ m.val then Piece.step b d else Piece.pass b _

variable (B : Slice a b)

def Code.emb (κ : Code L a b) (B : Slice a b) (i : Fin L) : B.Sub ↪ B.Full where
  toFun x s := (B.part s).pick (κ.letter i s) (x s)
  inj' _ _ h := funext fun s => ((B.part s).pick _).injective (congrFun h s)

def Tight (z t : ℕ) : Prop :=
  ∃ m : Mask a, ∀ s ∈ m.val, z^t * Fintype.card (B.part s).Y ≤ Fintype.card B.X

theorem Tight.mono {B : Slice a b} (h : Tight B z t) (hz : 1 ≤ z) {u : ℕ} (hu : u ≤ t) :
    Tight B z u := by
  obtain ⟨m,h⟩ := h
  exact ⟨m,fun s hs => (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hz hu)).trans (h s hs)⟩

theorem blank_good (a b z : ℕ) : Tight (Slice.blank a b) z 0 := by
  refine ⟨⟨univ,by simp⟩,fun s _ => ?_⟩
  rw [pow_zero,one_mul]
  exact le_rfl

def mark (b d : ℕ) (m : Mask a) : Slice a b where
  X := Mon b (d+1)
  finite := inferInstanceAs (Fintype (Mon b (d+1)))
  part := piece d m

theorem mark_good (m : Mask a) (hb : (d+1)*z^t = b) : Tight (mark b d m) z t := by
  refine ⟨m,fun s hs => ?_⟩
  change z^t * Fintype.card (piece (b := b) d m s).Y ≤ Fintype.card (Mon b (d+1))
  rw [piece,ite_eq_left hs]
  exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_eq (Mon.small hb)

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
      κ.emb (mark b d m) i w = x ∧ κ.emb (mark b d m) j w = y := by
  constructor
  · intro he
    choose w hw hw' using fun s => (piece_equal h s (x s) (y s)).mp (congrFun he s)
    exact ⟨w,funext hw,funext hw'⟩
  · rintro ⟨w,rfl,rfl⟩
    exact funext fun s => (piece_equal h s _ _).mpr ⟨w s,rfl,rfl⟩

end CDComplexity.SmallPower
