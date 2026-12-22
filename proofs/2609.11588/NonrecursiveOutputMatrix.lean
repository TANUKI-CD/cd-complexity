module

public import specs.«2609.11588».NonrecursiveOutputMatrix
public import proofs.Arithmetic.FusionOutputMatrix
public import proofs.Arithmetic.FineCounts

/-! Proofs of the prescribed nonrecursive output matrix in
`specs/2609.11588/NonrecursiveOutputMatrix.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe v
variable {κ : Type v}

theorem sharp_b_output_signs : Statements.SharpBOutputSigns (κ := κ) := by
  intro t
  by_cases ht : t.1 = 0 ∨ t.1 = 3 ∨ t.1 = 5
  · simp only [sharpBOutputSign, ht, ite_true]
    exact ⟨neg_ne_zero.mpr one_ne_zero, fine_scalar_values.2.2.1⟩
  · simp only [sharpBOutputSign, ht, ite_false]
    exact ⟨one_ne_zero, fine_scalar_values.2.1⟩

theorem sharp_b_output_rows_surjective : Statements.SharpBOutputRowsSurjective (κ := κ) := by
  intro pivot output
  rcases output with i | (u | i)
  · exact ⟨(0, i), rfl⟩
  · cases u
    exact ⟨(4, pivot), rfl⟩
  · exact ⟨(2, i), rfl⟩

theorem sharp_b_output_matrix_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpBOutputMatrixCorrect (κ := κ) := by
  constructor
  · intro products output
    rcases output with i | (u | i)
    all_goals
      simp [SharpBTerm, Fintype.sum_prod_type, Fin.sum_univ_succ, sharpBOutputRow,
        sharpBOutputSign, sharpBIndependentOutput, sub_eq_add_neg]
  · intro x y
    funext output
    rcases output with i | (u | i)
    all_goals simp [sharpBIndependentOutput, sharpBValue, sharpBLeft, sharpBRight]
    all_goals ring

theorem sharp_b_fused_output_dimensions [Fintype κ] : Statements.SharpBFusedOutputDimensions (κ := κ) := by
  constructor
  all_goals
    simp only [SharpBIndex, SharpBTerm, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_unit, Fintype.card_fin]
    ring

theorem sharp_b_fused_output_no_zero_rows_columns [DecidableEq κ] :
    Statements.SharpBFusedOutputNoZeroRowsColumns (κ := κ) := by
  intro pivot
  exact fusion_output_no_zero_rows_columns sharpBOutputRow sharpBOutputSign
    (sharp_b_output_rows_surjective pivot) (fun t => (sharp_b_output_signs t).1)

theorem sharp_b_fused_transpose_lower_bound [Fintype κ] [DecidableEq κ] :
    Statements.SharpBFusedTransposeLowerBound (κ := κ) := by
  intro pivot values count trace hcomplete
  have h := fusion_transpose_addition_lower_bound sharpBOutputRow sharpBOutputSign
    (sharp_b_output_rows_surjective pivot) (fun t => (sharp_b_output_signs t).1) values count trace hcomplete
  simpa only [SharpBIndex, Fintype.card_sum, Fintype.card_unit, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem sharp_b_factor_selectors_surjective : Statements.SharpBFactorSelectorsSurjective (κ := κ) := by
  intro pivot
  constructor
  · intro input
    rcases input with i | (u | i)
    · exact ⟨(2, i), rfl⟩
    · cases u
      exact ⟨(1, pivot), rfl⟩
    · exact ⟨(0, i), rfl⟩
  · intro input
    rcases input with i | (u | i)
    · exact ⟨(3, i), rfl⟩
    · cases u
      exact ⟨(0, pivot), rfl⟩
    · exact ⟨(1, i), rfl⟩

theorem sharp_b_fused_input_lower_bound [Fintype κ] [DecidableEq κ] :
    Statements.SharpBFusedInputLowerBound (κ := κ) := by
  intro pivot leftValues rightValues leftCount rightCount leftTrace rightTrace hleft hright
  have hsel := sharp_b_factor_selectors_surjective pivot
  have hl := coordinate_sum_addition_lower_bound leftValues leftCount leftTrace (by
    intro i
    obtain ⟨t, ht⟩ := hsel.1 i
    simpa only [ht] using hleft t)
  have hr := coordinate_sum_addition_lower_bound rightValues rightCount rightTrace (by
    intro i
    obtain ⟨t, ht⟩ := hsel.2 i
    simpa only [ht] using hright t)
  have hcard : Fintype.card (SharpBIndex κ) = 2 * Fintype.card κ + 1 := by
    simp only [SharpBIndex, Fintype.card_sum, Fintype.card_unit]
    omega
  rw [hcard] at hl hr
  omega

end MachineProofs.CayleyDickson.Proofs
