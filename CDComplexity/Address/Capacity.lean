import CDComplexity.Address.Size

/-!
# Storage for the addressing circuit

All volume estimates are bounds on numbers of copies, as powers of
two. In particular the shared array is counted once and not once for
each pattern. Constants depend on the fixed number of rows.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace CDComplexity.Address
open Fintype

variable {d b : ℕ}

def memoryFactor (d : ℕ) :=
  ((d+1) * 2^((d+1)^3) * 2^(d+1)) + 2^(d+1)

def storage (d : ℕ) := (d+1) + ((d+1)^3 + memoryFactor d)

theorem memory_size (d b : ℕ) :
    card (Memory (Patterns d b) (Rows d) (Fin b)) =
      2^(memoryFactor d * b^(d+1)) := by
  simp only [Memory,Work,Register,Block,Trace,Rows,Patterns,card_prod,card_fun,
    card_fin,card_finset,Walsh.Bit,ZMod.card,←pow_mul,←pow_add]
  congr 1
  unfold memoryFactor
  ring

theorem control_size (d b : ℕ) :
    card (Control (Rows d) (Fin b)) = 2^((d+1)^3*b^3) := by
  rw [bits_card]
  simp only [Rows,card_prod,card_fin]
  congr 1
  ring

theorem site_size (d : ℕ) (hb : 1 ≤ b) :
    card (Site (Patterns d b) (Rows d) (Fin b)) ≤ 2^((d+1)*b^2) := by
  rw [site_card,←pow_add]
  apply le_trans (b := b^((d+1)*b))
  · apply Nat.pow_le_pow_right hb
    have := Nat.le_mul_of_pos_right (d+1) hb
    omega
  · apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := b)).le _).trans
    rw [←pow_mul]
    exact le_of_eq (by ring)

theorem copies_bound (hd : 2 ≤ d) (hb : 1 ≤ b) :
    copies d b ≤ 2^(storage d * b^(d+1)) := by
  unfold copies Copies
  rw [card_prod,card_prod (Control _ _),control_size,memory_size]
  apply (Nat.mul_le_mul_right _ (site_size d hb)).trans
  rw [←pow_add,←pow_add,storage,add_mul (d+1) (_+memoryFactor d),add_mul ((d+1)^3)]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega)))
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))) _)

theorem charge_eq (d b n r : ℕ) :
    charge d b n r = 9^(d+1)*b * (2*((d+1)*b*((b+2)*2)) +
      (Local.work n r + 2*((d+1)^3*b^3) + 1)) := by
  simp only [charge,overhead,flowRate,lineRate,Triple,Letter,Rows,card_prod,card_option,card_fin]
  ring

end CDComplexity.Address
