import CDComplexity.Local.Valid

/-!
# A common bound for all the alternating steps

The coefficient table can be charged to the batch even when it is
formed independently at every edge. The other operations at an edge
are charged to its reduced width.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local

variable {L p r K B Z D a n : ℕ}

def tableSize (p r K : ℕ) := 2^(p*r) * (K*2)

def work (p r : ℕ) := 4^p * (2*rate p r + 3)

def roundCost (L p r Z : ℕ) := (2^L*(2*work p r + 6) + 2*walshCost L)*Z

def multiplier (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + 2^a * (multiplier a n + 1) + 1

theorem round_pos (L p r : ℕ) (hz : 1 ≤ Z) : 1 ≤ roundCost L p r Z := by
  unfold roundCost
  change 0 < _
  positivity

theorem budget_bound (h : tableSize p r K ≤ Z) : budget p r K Z ≤ work p r * Z := by
  rw [work,mul_assoc,budget]
  apply Nat.mul_le_mul_left
  unfold tableSize at h
  nlinarith

theorem budget_scaled (h : tableSize p r K * L ≤ Z) (hd : D * L ≤ Z) :
    L * budget p r K D ≤ work p r * Z := by
  rw [budget,work,mul_assoc (4^p),mul_left_comm L]
  apply Nat.mul_le_mul_left
  unfold tableSize at h
  nlinarith [Nat.mul_le_mul_left (2*rate p r+2) hd]

structure Room (L p r K Z : ℕ) : Prop where
  pos : 1 ≤ L
  labels : L ≤ K
  fits : tableSize p r K * L ≤ Z

namespace Room
variable (h : Room L p r K Z)
include h

theorem table : tableSize p r K ≤ Z :=
  (Nat.le_mul_of_pos_right _ h.pos).trans h.fits

theorem directions : L ≤ Z := by
  apply h.labels.trans
  apply le_trans _ h.table
  unfold tableSize
  exact (show K ≤ K*2 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem size : 1 ≤ Z := h.pos.trans h.directions

theorem center : centerCost L p r K Z ≤ roundCost L p r Z := by
  have h₁ := Nat.mul_le_mul_left (2^L) (budget_bound h.table)
  have h₂ := Nat.mul_le_mul_left (2^L) ((budget_mono le_rfl h.labels le_rfl).trans
    (budget_bound h.table))
  have h₃ := Nat.mul_le_mul_left (2^L) h.size
  unfold centerCost roundCost
  linarith [Nat.zero_le (2^L * Z)]

theorem terminal (hd : D*L ≤ Z) :
    2^L*(L*(edgeCost p r K D + 1)+1) ≤ roundCost L p r Z := by
  apply le_trans (b := 2^L*((2*work p r+6)*Z))
  · apply Nat.mul_le_mul_left
    unfold edgeCost
    nlinarith [budget_scaled h.fits hd,h.directions,h.size]
  · rw [← mul_assoc,roundCost]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem step (a n : ℕ) :
    centerCost L p r K Z + Fintype.card (Mask a)*(multiplier a n * roundCost L p r Z + 1) + 1 ≤
      multiplier a (n+1) * roundCost L p r Z := by
  have hr := round_pos L p r h.size
  rw [multiplier]
  apply le_trans (Nat.add_le_add (Nat.add_le_add h.center
    (Nat.mul_le_mul (Mask.card a) (Nat.add_le_add_left hr _))) hr)
  exact le_of_eq (by ring)

end Room
end CDComplexity.Local
