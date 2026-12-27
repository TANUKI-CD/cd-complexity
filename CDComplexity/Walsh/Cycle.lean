import CDComplexity.Walsh.Potter
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

/-! # Cyclic matrices for evaluating a product of b factors -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset
open scoped Kronecker Fin.CommRing

variable {R : Type*} [CommRing R] {b : ℕ} [NeZero b] {q : R}

def cycle (u : Fin b → R) : Matrix (Fin b) (Fin b) R :=
  Matrix.of fun i j => if i+1=j then u i else 0

def clock (q : R) (b : ℕ) : Matrix (Fin b) (Fin b) R :=
  diagonal fun i => q^i.val

theorem cycle_entry (u : Fin b → R) (n : ℕ) (i j : Fin b) :
    (cycle u ^ n) i j = if i+(n:Fin b)=j then ∏ l ∈ range n, u (i+(l:Fin b)) else 0 := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,Fintype.sum_eq_single (i+(n:Fin b))]
    · rw [ih]
      simp [cycle,prod_range_succ,add_assoc]
    · intro m hm
      simp [ih,Ne.symm hm]

theorem cycle_power (u : Fin b → R) : cycle u ^ b = (∏ i, u i) • (1 : Matrix (Fin b) (Fin b) R) := by
  ext i j
  have he : (∏ l ∈ range b, u (i+(l:Fin b))) = ∏ l, u l := by
    rw [prod_range]
    refine Fintype.prod_equiv (Equiv.addLeft i) _ _ fun j => ?_
    rw [show (j.val:Fin b) = j by
      ext;rw [Fin.val_natCast,Nat.mod_eq_of_lt j.isLt]]
    rfl
  rw [cycle_entry,he]
  by_cases h : i=j <;> simp [h]

omit [NeZero b] in
theorem clock_power (hq : Principal q b) :
    clock q b ^ b = (1 : Matrix (Fin b) (Fin b) R) := by
  rw [clock,diagonal_pow]
  apply Eq.trans _ diagonal_one
  congr 1
  ext i
  rw [Pi.pow_apply,←pow_mul,mul_comm,pow_mul,hq.pow,one_pow]

theorem cycle_phase (hq : Principal q b) (u : Fin b → R) :
    cycle u * clock q b = q • (clock q b * cycle u) := by
  have h (i : Fin b) : q^(i+1:Fin b).val = q*q^i.val := by
    cases b with
    | zero => exact (Nat.lt_irrefl _ hq.pos).elim
    | succ n =>
      rw [Fin.val_add_one,←pow_succ']
      split
      · next he => rw [he,Fin.val_last,hq.pow,pow_zero]
      · rfl
  ext i j
  rw [clock,mul_diagonal,Matrix.smul_apply,diagonal_mul,cycle,Matrix.of_apply,smul_eq_mul]
  split
  · next he => rw [←he,h];ring
  · simp

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem tensor_pow (A : Matrix I I R) (B : Matrix J J R) (n : ℕ) :
    (A ⊗ₖ B)^n = (A^n) ⊗ₖ (B^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,←mul_kronecker_mul,←pow_succ,←pow_succ]

theorem extend_power (hq : Principal q b) {M : Matrix I I R} {p : R} (hp : M^b = p • (1 : Matrix I I R))
    (u : Fin b → R) :
    (M ⊗ₖ clock q b + (1 : Matrix I I R) ⊗ₖ cycle u)^b =
      (p + ∏ i, u i) • (1 : Matrix (I × Fin b) (I × Fin b) R) := by
  rw [hq.power,tensor_pow,tensor_pow,hp,clock_power hq,cycle_power,one_pow,smul_kronecker,
    kronecker_smul,one_kronecker_one,add_smul]
  rw [←mul_kronecker_mul,←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    cycle_phase hq,kronecker_smul]

end CDComplexity.Walsh
