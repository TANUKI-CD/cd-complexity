import CDComplexity.Local.Code
import Mathlib.Data.Sym.Card

/-!
# Insertion and deletion of letters

A monomial of degree at most d is a multiset of exactly d letters
if we pad with a blank. Insertion of a nonblank letter is injective.
For unequal letters, equality after insertion factors through the
smaller space by multiset cancellation.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local

abbrev Mon (b d : ℕ) := Sym (Option (Fin b)) d

namespace Mon
variable {b d g : ℕ}

def put (d : ℕ) (v : Fin b) : Mon b d ↪ Mon b (d+1) where
  toFun := Sym.cons (some v)
  inj' s t := (Sym.cons_inj_right _ s t).mp

theorem exchange (x y : Mon b (d+1)) {i j : Fin b} (h : i ≠ j) :
    put (d+1) j x = put (d+1) i y ↔ ∃ z : Mon b d, put d i z = x ∧ put d j z = y := by
  constructor
  · intro he
    have hi : some i ∈ Sym.cons (some j) x := by
      change some i ∈ put (d+1) j x
      rw [he]
      exact Sym.mem_cons_self _ _
    have hx := (Sym.mem_cons.mp hi).resolve_left (fun e => h (Option.some.inj e))
    obtain ⟨z,rfl⟩ := Sym.exists_cons_of_mem hx
    refine ⟨z,rfl,(put _ i).injective ?_⟩
    exact (Sym.cons_swap ..).trans he
  · rintro ⟨z,rfl,rfl⟩
    exact Sym.cons_swap ..

theorem size (b d : ℕ) : Fintype.card (Mon b d) = (b+d).choose d := by
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
  congr 1
  omega

theorem pos (b d : ℕ) : 0 < Fintype.card (Mon b d) := by
  rw [size]; exact Nat.choose_pos (by omega)

theorem bits (hd : d ≤ b) : Fintype.card (Mon b d) ≤ 2^(2*b) := by
  rw [size]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem ratio (b d : ℕ) :
    Fintype.card (Mon b (d+1)) * (d+1) = Fintype.card (Mon b d) * (b+d+1) := by
  rw [size,size,← Nat.add_assoc,Nat.choose_succ_succ',add_mul,
    Nat.choose_succ_right_eq, Nat.add_sub_cancel]
  ring

theorem small (hb : (d+1)*g = b) :
    (g+1)*Fintype.card (Mon b d) = Fintype.card (Mon b (d+1)) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < d+1 by omega)
  rw [ratio,←hb]
  ring

theorem big (hb : (d+1)*g = b) :
    Fintype.card (Mon b (d+1+1)) ≤ (g+1)*Fintype.card (Mon b (d+1)) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d+1+1 by omega)
  rw [ratio,mul_comm (g+1),mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← hb]
  nlinarith

end Mon
end CDComplexity.Local
