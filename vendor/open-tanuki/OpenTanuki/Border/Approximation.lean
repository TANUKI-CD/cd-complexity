import OpenTanuki.Border.Degeneration
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A polynomial approximation of order `h` represents `t ^ h` times a family by a sum
of pure tensors over the polynomial ring. The coefficient of degree `h` gives an exact
decomposition with at most `(h + 2).choose 2` times as many terms. Over a field, dividing
the family by `t ^ h` also gives a border rank bound. -/

namespace OpenTanuki

open Finset

variable {R : Type*} [CommRing R] {m n k r h : ℕ}

private def coefficientSplits (h : ℕ) : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
  (antidiagonal h).sigma fun a => antidiagonal a.1

private theorem card_coefficientSplits (h : ℕ) : (coefficientSplits h).card = (h + 2).choose 2 := by
  rw [coefficientSplits, Finset.card_sigma]
  simp_rw [Finset.Nat.card_antidiagonal]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => i + 1)]
  simpa only [Nat.choose_one_right] using Nat.sum_range_add_choose h 1

private theorem coeff_mul_three (a b c : Polynomial R) (h : ℕ) :
    (a * b * c).coeff h = ∑ x : ↥(coefficientSplits h),
      a.coeff x.1.2.1 * b.coeff x.1.2.2 * c.coeff x.1.1.2 := by
  rw [Polynomial.coeff_mul, Finset.sum_coe_sort (s := coefficientSplits h)
    (f := fun x => a.coeff x.2.1 * b.coeff x.2.2 * c.coeff x.1.2),
    coefficientSplits, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Polynomial.coeff_mul, Finset.sum_mul]

namespace Tensor

/-- Take the coefficient of degree `h` at every tensor coordinate. -/
def polynomialCoeff (T : Tensor m n k (Polynomial R)) (h : ℕ) : Tensor m n k R :=
  fun i j o => (T i j o).coeff h

end Tensor

namespace Decomposition

/-- Taking a polynomial coefficient replaces each term by one term for each split of its degree. -/
noncomputable def polynomialCoeff {T : Tensor m n k (Polynomial R)} (d : Decomposition T r)
    (h : ℕ) : Decomposition (T.polynomialCoeff h) (r * (h + 2).choose 2) := by
  classical
  let e : Fin r × ↥(coefficientSplits h) ≃ Fin (r * (h + 2).choose 2) :=
    Fintype.equivFinOfCardEq (by simp [card_coefficientSplits])
  refine ⟨fun t i => (d.a (e.symm t).1 i).coeff (e.symm t).2.1.2.1,
    fun t j => (d.b (e.symm t).1 j).coeff (e.symm t).2.1.2.2,
    fun t o => (d.c (e.symm t).1 o).coeff (e.symm t).2.1.1.2, fun i j o => ?_⟩
  rw [← Equiv.sum_comp e]
  simp only [Tensor.polynomialCoeff, d.coefficients, Polynomial.finsetSum_coeff,
    Equiv.symm_apply_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ => coeff_mul_three _ _ _ _

end Decomposition

/-- A polynomial approximation of order `h` has `r` polynomial terms whose sum is `t ^ h`
times a family with constant coefficient `T`. -/
def HasPolynomialApproximation (T : Tensor m n k R) (r h : ℕ) : Prop :=
  ∃ Q : Tensor m n k (Polynomial R), Q.polynomialCoeff 0 = T ∧
    HasDecomposition (fun i j o => Polynomial.X ^ h * Q i j o) r

/-- An approximation of order `h` with `r` terms gives a rank bound of `(h + 2).choose 2 * r`. -/
theorem HasPolynomialApproximation.tensorRank_le {T : Tensor m n k R}
    (H : HasPolynomialApproximation T r h) : tensorRank T ≤ (h + 2).choose 2 * r := by
  obtain ⟨Q, rfl, ⟨d⟩⟩ := H
  have he : (Tensor.polynomialCoeff (fun i j o => Polynomial.X ^ h * Q i j o) h) =
      Q.polynomialCoeff 0 := by
    funext i j o
    simpa only [Tensor.polynomialCoeff, zero_add] using Polynomial.coeff_X_pow_mul (Q i j o) h 0
  have hd := OpenTanuki.tensorRank_le (d.polynomialCoeff h)
  rw [he, Nat.mul_comm] at hd
  exact hd

/-- A polynomial approximation over a field gives a polynomial degeneration of the same length. -/
theorem HasPolynomialApproximation.hasPolynomialDegeneration {F : Type*} [Field F]
    {T : Tensor m n k F} (H : HasPolynomialApproximation T r h) : HasPolynomialDegeneration T r := by
  obtain ⟨Q, rfl, ⟨d⟩⟩ := H
  let f := algebraMap (Polynomial F) (FractionRing (Polynomial F))
  let u := f (Polynomial.X ^ h)
  have hu : u ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr
    (pow_ne_zero _ Polynomial.X_ne_zero)
  refine ⟨Q, fun i j o => (Polynomial.coeff_zero_eq_eval_zero (Q i j o)).symm, ⟨?_⟩⟩
  have he : u⁻¹ • (fun i j o => f (Polynomial.X ^ h * Q i j o)) =
      (fun i j o => f (Q i j o)) := by
    funext i j o
    change u⁻¹ * f (Polynomial.X ^ h * Q i j o) = f (Q i j o)
    rw [map_mul, ← mul_assoc]
    change (u⁻¹ * u) * f (Q i j o) = f (Q i j o)
    rw [inv_mul_cancel₀ hu, one_mul]
  exact he ▸ (d.map f).smul u⁻¹

end OpenTanuki
