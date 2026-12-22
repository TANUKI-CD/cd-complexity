module

public import specs.«2609.11588».ParameterizedBenchmarkRank
public import proofs.«2609.11588».ParameterizedAlternatingRank
public import proofs.«2609.11588».PackedReconstruction

/-! Proofs of the parameterized full real rank statements in
`specs/2609.11588/ParameterizedBenchmarkRank.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem sharp_residual_reconstruction_bridge : Statements.SharpResidualReconstructionBridge (R := R) := by
  intro μ n x y
  have h := sharp_reconstruction_bridge μ n x y (0 : Coordinates R n) (by simp [realPart])
  simpa only [sharpScalarImaginaryValue, sharpResidualValue, Pi.zero_apply, add_zero] using h

theorem full_multiplication_rank_step : Statements.FullMultiplicationRankStep (R := R) := by
  intro μ half hh n hn r hr
  let pivot := Classical.choice (nonunit_index_nonempty n hn)
  have hb := sharp_residual_product_rank pivot (fun i => pairingWeights μ n i.val)
  have hg := bilinear_rank_linear_composition
    (sharpResidualValue (fun i : NonunitIndex n => pairingWeights μ n i.val))
    (3 * Fintype.card (NonunitIndex n) + 1) hb
    (packScalarVector n) (packScalarVector n) (unpackScalarVector n)
  rw [nonunit_index_card] at hg
  have hp : 0 < 2 ^ n := pow_pos (by decide) n
  have hcount : 3 * (2 ^ n - 1) + 1 = 3 * 2 ^ n - 2 := by omega
  rw [hcount] at hg
  have hi := bilinear_rank_linear_composition
    (fun x y : NonunitIndex n → R => alternating μ half n (insertNonunit n x) (insertNonunit n y)) r hr
    (restrictNonunit n) (restrictNonunit n) (LinearMap.id : Coordinates R n →ₗ[R] Coordinates R n)
  simp only [LinearMap.id_apply, insert_restrict_nonunit] at hi
  have h := bilinear_rank_addition _ _ (3 * 2 ^ n - 2) r hg hi
  have hf : (fun x y : Coordinates R n =>
      unpackScalarVector n (sharpResidualValue (fun i : NonunitIndex n => pairingWeights μ n i.val)
        (packScalarVector n x) (packScalarVector n y)) +
      alternating μ half n (imaginaryPart x) (imaginaryPart y)) = multiply μ n := by
    funext x y
    rw [sharp_residual_reconstruction_bridge]
    have hm := scalar_imaginary_product μ half hh n (realPart x) (realPart y)
      (imaginaryPart x) (imaginaryPart y) (imaginary_part_is_imaginary n x) (imaginary_part_is_imaginary n y)
    rw [← scalar_imaginary_split n x, ← scalar_imaginary_split n y] at hm
    exact hm.symm
  rw [hf, Nat.add_comm] at h
  exact h

omit [CommRing R] in
theorem full_rank_budget_closed : Statements.FullRankBudgetClosed := by
  intro n hn
  have hreal := real_rank_budget_closed n hn
  have hp : 2 ≤ 3 * 2 ^ n := by have h : 0 < 2 ^ n := pow_pos (by decide) n; omega
  have hcast : ((3 * 2 ^ n - 2 : ℕ) : ℤ) = 3 * 2 ^ n - 2 := by
    rw [Int.natCast_sub hp]
    push_cast
    rfl
  have hpow : (2 : ℤ) ^ n = 8 * 2 ^ (n - 3) := by
    conv_lhs => rw [show n = (n - 3) + 3 by omega]
    rw [pow_add]
    ring
  rw [Nat.cast_add, hreal, hcast, hpow]
  ring

omit [CommRing R] in
theorem parameterized_full_budget_rank : Statements.ParameterizedFullBudgetRank := by
  intro μ hμ n hn
  exact full_multiplication_rank_step μ (1 / 2) (by norm_num) n hn
    (realAlternatingRankBudget n) (parameterized_real_budget_rank μ hμ n)

omit [CommRing R] in
theorem parameterized_multiplication_ranks : Statements.ParameterizedMultiplicationRanks := by
  intro μ hμ
  have h := parameterized_full_budget_rank μ hμ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [realAlternatingRankBudget] using h 1 (by omega)
  · simpa [realAlternatingRankBudget] using h 2 (by omega)
  · simpa [realAlternatingRankBudget] using h 3 (by omega)
  · intro n hn
    have hc := congrArg Int.toNat (full_rank_budget_closed n hn)
    simp only [Int.toNat_natCast] at hc
    rw [← hc]
    exact h n (by omega)

end MachineProofs.CayleyDickson.Proofs
