import CDComplexity.Local.Fit

/-!
# Integer choice of parameters

For sufficiently many directions the smallest integer root gives
space for all the tables and contributes at most a constant factor
from rounding. No real logarithms are needed to choose the indices.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local

variable {L a b z e : ℕ}

def cutoff (a e : ℕ) := (allowance a * 2^(2*e) + 1)^(a*a)

theorem choose_root (ha : a*a = 4*e) (he : 1 ≤ e) (hl : cutoff a e < L) :
    ∃ z : ℕ, 1 ≤ z ∧ L ≤ z^(a*a) ∧ z^(a*a) ≤ 2^(a*a)*L ∧ allowance a*z^(2*e) ≤ L := by
  have hn : a*a ≠ 0 := by omega
  have ex : ∃ z : ℕ, L ≤ z^(a*a) := ⟨L,Nat.le_self_pow hn L⟩
  let z := Nat.find ex
  have hc : L ≤ z^(a*a) := Nat.find_spec ex
  have hs : allowance a * 2^(2*e) + 1 < z := by
    by_contra! h
    exact hl.not_ge (hc.trans (Nat.pow_le_pow_left h _))
  obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero (show z ≠ 0 by omega)
  rw [hy] at hs hc
  have h₀ : 1 ≤ y := by omega
  have hm : y^(a*a) < L :=
    lt_of_not_ge (Nat.find_min ex (show y < z by omega))
  refine ⟨y+1,by omega,hc,?_,?_⟩
  · exact (Nat.pow_le_pow_left (show y+1 ≤ 2*y by omega) _).trans
      (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hm.le)
  · have hy' : allowance a * 2^(2*e) ≤ y^(2*e) :=
      (show allowance a * 2^(2*e) ≤ y by omega).trans (Nat.le_self_pow (by omega) _)
    calc
      _ ≤ allowance a * (2*y)^(2*e) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = allowance a * 2^(2*e) * y^(2*e) := by rw [mul_pow,mul_assoc]
      _ ≤ y^(2*e) * y^(2*e) := Nat.mul_le_mul_right _ hy'
      _ = y^(a*a) := by rw [←pow_add,show 2*e+2*e = a*a by omega]
      _ ≤ L := hm.le

theorem large_plan (ha : a*a = 4*e) (he : a+1 ≤ e) (hl : cutoff a e < L) :
    ∃ (z : ℕ) (ρ : Plan L a (alphabet a*z^e) z),
      z^(a*a) ≤ 2^(a*a)*L ∧ ρ.batch ≤ 2^L ∧ fullTable L a (alphabet a*z^e) ≤ 2^L := by
  obtain ⟨z,hz,hc,hu,hw⟩ := choose_root ha (by omega) hl
  obtain ⟨ρ⟩ := make_plan (by omega) hz he hc ha
  exact ⟨z,ρ,hu,ρ.fit (by omega) rfl hw⟩

end CDComplexity.Local
