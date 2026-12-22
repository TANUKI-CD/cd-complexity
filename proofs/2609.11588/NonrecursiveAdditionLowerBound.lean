module

public import specs.«2609.11588».NonrecursiveAdditionLowerBound
public import proofs.Arithmetic.FusionAdditionMinimum
public import proofs.Arithmetic.FusionOutputEvaluation
public import proofs.«2609.11588».NonrecursiveOutputMatrix
public import proofs.«2609.11588».StandardBFusion

/-! Proofs of source Proposition 4.1's unrestricted lower
bound in `specs/2609.11588/NonrecursiveAdditionLowerBound.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic

universe v
variable {κ : Type v} [Fintype κ] [DecidableEq κ]

theorem sharp_b_fused_independent_matrix : Statements.SharpBFusedIndependentMatrix (κ := κ) := by
  intro products output
  have hrows (evaluation : Fin 3) (o : SharpBIndex κ) :
      fusionRealOutputValue sharpBOutputRow sharpBOutputSign products evaluation o =
        sharpBIndependentOutput (fun term => products (evaluation, term)) o :=
    sharp_b_output_matrix_correct.1 _ _
  have heval := Arithmetic.Proofs.fusion_output_matrix_evaluation sharpBOutputRow sharpBOutputSign products output
  simpa only [hrows, complexFusionReconstructionValue, Bool.false_eq_true, ite_false, ite_true] using heval

theorem sharp_b_fused_output_addition_minimum : Statements.SharpBFusedOutputAdditionMinimum (κ := κ) := by
  intro pivot
  have h := Arithmetic.Proofs.fusion_output_addition_minimum sharpBOutputRow sharpBOutputSign
    (sharp_b_output_rows_surjective pivot) (fun term => (sharp_b_output_signs term).1)
  simpa only [SharpBTerm, Fintype.card_prod, Fintype.card_fin, ← Nat.mul_assoc] using h

theorem sharp_b_fused_addition_lower_bound : Statements.SharpBFusedAdditionLowerBound (κ := κ) := by
  intro pivot leftValues rightValues leftCount rightCount outputCount hl hr hleft hright houtput
  have hinput := sharp_b_fused_input_lower_bound pivot leftValues rightValues leftCount rightCount hl hr hleft hright
  have houtputBound := Arithmetic.Proofs.linear_matrix_minimum_le _ outputCount houtput
  rw [sharp_b_fused_output_addition_minimum pivot] at houtputBound
  omega

theorem sharp_b_prescribed_addition_optimal : Statements.SharpBPrescribedAdditionOptimal (κ := κ) := by
  refine ⟨sharp_b_fused_addition_lower_bound, ?_⟩
  intro pivot
  have hcounts := standard_complex_b_program_counts pivot
  exact ⟨hcounts.1, hcounts.2.1⟩

omit [Fintype κ] [DecidableEq κ] in
theorem fast_cd_proposition_41 : Statements.FastCDProposition41 := by
  intro k hk
  have hexponent : 1 ≤ k - 1 := by omega
  have hpower : 2 ≤ 2 ^ (k - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexponent
  have hm : 0 < 2 ^ (k - 1) - 1 := by omega
  let pivot : Fin (2 ^ (k - 1) - 1) := ⟨0, hm⟩
  have hcounts := standard_complex_b_program_counts pivot
  refine ⟨pivot, ?_, ?_, sharp_b_fused_addition_lower_bound⟩
  · simpa only [Fintype.card_fin] using hcounts.1
  · simpa only [Fintype.card_fin] using hcounts.2.1

end MachineProofs.CayleyDickson.Proofs
