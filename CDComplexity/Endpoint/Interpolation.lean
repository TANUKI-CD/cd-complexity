import CDComplexity.Endpoint.Denominators
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomial identity testing on an integer grid

If the first d positive integers are units, the grid from 0 to d
determines polynomials of total degree at most d. No integral
domain assumption is necessary.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint
open Matrix MvPolynomial Finset

variable {R σ : Type*} [CommRing R] [Fintype σ] {t : ℕ}

private theorem univariate (h : UnitsTo R t) :
    ∃ W : ℕ → Fin (2^t+1) → R, ∀ a b : ℕ, a ≤ 2^t → b ≤ 2^t →
      ∑ i, W a i * (i.val:R)^b = if a=b then 1 else 0 := by
  let x : Fin (2^t+1) → R := fun i => i.val
  let V := vandermonde x
  have hv : IsUnit V.det := by
    rw [show V = vandermonde x from rfl,det_vandermonde]
    apply IsUnit.prod_iff.mpr
    intro i _
    apply IsUnit.prod_iff.mpr
    intro j hj
    have hji : i.val < j.val := (show i < j from mem_Ioi.mp hj)
    simpa only [Nat.cast_sub hji.le,x] using h (j.val-i.val) (by omega) (by omega)
  refine ⟨fun a i => if ha : a ≤ 2^t then V⁻¹ ⟨a,Nat.lt_succ_of_le ha⟩ i else 0,?_⟩
  intro a b ha hb
  have he := congrArg (fun M : Matrix _ _ R => M ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩) (V.nonsing_inv_mul hv)
  simpa [ha,Matrix.mul_apply,V,vandermonde_apply,x,Matrix.one_apply] using he

private theorem selector [DecidableEq σ] (W : ℕ → Fin (2^t+1) → R)
    (h : ∀ a b : ℕ, a ≤ 2^t → b ≤ 2^t →
      ∑ i, W a i * (i.val:R)^b = if a=b then 1 else 0)
    (u v : σ →₀ ℕ) (hu : ∀ i, u i ≤ 2^t) (hv : ∀ i, v i ≤ 2^t) [Decidable (u=v)] :
    ∑ x : σ → Fin (2^t+1), (∏ i, W (u i) (x i)) *
        (∏ i ∈ v.support, ((x i).val:R)^v i) = if u=v then 1 else 0 := by
  classical
  have hsub (x : σ → Fin (2^t+1)) :
      (∏ i ∈ v.support, ((x i).val:R)^v i) = ∏ i, ((x i).val:R)^v i := by
    apply prod_subset (subset_univ _)
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi,pow_zero]
  have he := Fintype.prod_sum (fun (i : σ) (j : Fin (2^t+1)) => W (u i) j * (j.val:R)^v i)
  simp only [hsub,← prod_mul_distrib,← he]
  simp_rw [fun i => h _ _ (hu i) (hv i)]
  simp [prod_boole,← Finsupp.ext_iff]

theorem grid_zero (h : UnitsTo R t) {P : MvPolynomial σ R}
    (hp : P.totalDegree ≤ 2^t) (he : ∀ x : σ → R, eval x P = 0) : P = 0 := by
  classical
  obtain ⟨W,hw⟩ := univariate h
  have hd (m) (hm : m ∈ P.support) (i : σ) : m i ≤ 2^t :=
    (monomial_le_degreeOf i hm).trans ((P.degreeOf_le_totalDegree i).trans hp)
  apply MvPolynomial.ext
  intro u
  change P.coeff u = 0
  by_contra hu
  have hum := mem_support_iff.mpr hu
  have hx : ∑ x : σ → Fin (2^t+1), (∏ i, W (u i) (x i)) *
      eval (fun i => ((x i).val:R)) P = 0 := by simp [he]
  simp only [eval_eq,mul_sum] at hx
  rw [sum_comm] at hx
  apply hu
  refine Eq.trans ?_ hx
  rw [sum_eq_single_of_mem u hum]
  · simpa [mul_left_comm,mul_sum] using
      congrArg (fun r => P.coeff u * r) (selector W hw u u (hd _ hum) (hd _ hum)).symm
  · intro v hv hne
    simpa [mul_left_comm,mul_sum,hne.symm] using
      congrArg (fun r => P.coeff v * r) (selector W hw u v (hd _ hum) (hd _ hv))

end CDComplexity.Endpoint
