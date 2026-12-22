module

public import specs.LoopAlgebras.Decomposition
public import proofs.«2609.11588».Coefficients
public import proofs.LoopAlgebras.SignedBasis

/-! Proofs connecting signed basis multiplication, signed convolution,
and the loop algebra decomposition. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs
universe u
variable {R : Type u} [CommRing R]

open CayleyDickson
open CayleyDickson.Proofs

theorem coefficient_basis_apply : Statements.CoefficientBasisApply (R := R) := by
  intro n p i
  by_cases hi : i = p <;> simp [coefficientBasis, mapCoefficients, integerBasis, hi]

theorem basis_expansion : Statements.BasisExpansion (R := R) := by
  intro n x
  funext i
  simp [Finset.sum_apply, coefficient_basis_apply, Pi.smul_apply, smul_eq_mul]

theorem coefficient_basis_product : Statements.CoefficientBasisProduct (R := R) := by
  intro n p q
  have h := map_multiply (Int.castRingHom R) (fun _ => (-1 : ℤ)) n
    (integerBasis n p) (integerBasis n q)
  rw [unsigned_basis_rule] at h
  cases hσ : twist n p q <;>
    simpa [coefficientBasis, signCoefficient, hσ, CayleyDickson.Proofs.map_neg] using h.symm

theorem multiply_sum_left (μ : ℕ → R) : Statements.MultiplySumLeft μ := by
  intro n f y
  have h (s : Finset (Index n)) : multiply μ n (∑ p ∈ s, f p) y =
      ∑ p ∈ s, multiply μ n (f p) y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih => simp [Finset.sum_insert, hp, add_multiply, ih]
  exact h Finset.univ

theorem multiply_sum_right (μ : ℕ → R) : Statements.MultiplySumRight μ := by
  intro n x f
  have h (s : Finset (Index n)) : multiply μ n x (∑ p ∈ s, f p) =
      ∑ p ∈ s, multiply μ n x (f p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih => simp [Finset.sum_insert, hp, multiply_add, ih]
  exact h Finset.univ

theorem standard_product_convolution : Statements.StandardProductConvolution (R := R) := by
  intro n x y
  have h : multiply (fun _ => (-1 : R)) n x y =
      ∑ p : Index n, ∑ q : Index n,
        (x p * y q * signCoefficient R (twist n p q)) • coefficientBasis R n (xorIndex p q) := by
    conv_lhs => rw [← basis_expansion n x, ← basis_expansion n y]
    simp_rw [multiply_sum_left, multiply_sum_right, smul_multiply, multiply_smul,
      coefficient_basis_product, ← mul_smul]
    simp only [mul_assoc]
  rw [h]
  funext k
  simp [twistedProduct, Finset.sum_apply, coefficient_basis_apply, Pi.smul_apply,
    smul_eq_mul, mul_ite, eq_comm]

theorem loop_product_coordinates : Statements.LoopProductCoordinates (R := R) := by
  intro n x y
  constructor <;> intro k
  all_goals
    simp only [loopProduct, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    cases hσ : twist n p q <;> by_cases hi : xorIndex p q = k <;>
      simp [signedMultiply, hσ, hi] <;> ring

set_option linter.unusedSimpArgs false in
theorem decomposition_multiplicative : Statements.DecompositionMultiplicative (R := R) := by
  intro n x y
  rcases loop_product_coordinates n x y with ⟨hpos, hneg⟩
  constructor <;> funext k
  · change loopProduct n x y (false, k) + loopProduct n x y (true, k) = _
    rw [hpos, hneg]
    simp only [xorProduct, quotientCoordinates]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    cases hσ : twist n p q <;> by_cases hi : xorIndex p q = k <;> simp [hσ, hi] <;> ring
  · change loopProduct n x y (false, k) - loopProduct n x y (true, k) = _
    rw [hpos, hneg, standard_product_convolution]
    simp only [twistedProduct, evaluationCoordinates]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    cases hσ : twist n p q <;> by_cases hi : xorIndex p q = k <;>
      simp [hσ, hi, signCoefficient] <;> ring

end MachineProofs.LoopAlgebras.Proofs
