module

public import specs.Arithmetic.FusionOutputMatrix
public import proofs.Arithmetic.LinearFormPrograms
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! Proofs of the independent-product output matrix statements
in `specs/Arithmetic/FusionOutputMatrix.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v w
variable {ο : Type v} [DecidableEq ο] {τ : Type w}

theorem fusion_transpose_form_evaluation [Fintype ο] :
    Statements.FusionTransposeFormEvaluation (ο := ο) (τ := τ) := by
  intro row ε input column
  simp [fusionTransposeForm, Matrix.mulVec, dotProduct, smul_eq_mul]

theorem fusion_transpose_pair_forms [Fintype ο] :
    Statements.FusionTransposePairForms (ο := ο) (τ := τ) := by
  intro row ε t
  constructor
  · ext input
    simp [fusionTransposeForm, fusionOutputMatrix, fusionOutputWeight, Fintype.sum_prod_type,
      coordinatePairForm]
    ring
  · constructor
    · ext input
      simp [fusionTransposeForm, fusionOutputMatrix, fusionOutputWeight, Fintype.sum_prod_type,
        coordinatePairForm]
      ring
    · ext input
      simp [fusionTransposeForm, fusionOutputMatrix, fusionOutputWeight, Fintype.sum_prod_type]

theorem fusion_output_no_zero_rows_columns :
    Statements.FusionOutputNoZeroRowsColumns (ο := ο) (τ := τ) := by
  intro row ε hrow hε
  constructor
  · rintro ⟨part, output⟩
    obtain ⟨t, ht⟩ := hrow output
    refine ⟨(0, t), ?_⟩
    cases part <;> simp [fusionOutputMatrix, fusionOutputWeight, ht, hε t]
  · rintro ⟨evaluation, t⟩
    fin_cases evaluation
    · exact ⟨(false, row t), by simpa [fusionOutputMatrix, fusionOutputWeight] using hε t⟩
    · exact ⟨(false, row t), by simpa [fusionOutputMatrix, fusionOutputWeight] using hε t⟩
    · exact ⟨(true, row t), by simpa [fusionOutputMatrix, fusionOutputWeight] using hε t⟩

theorem fusion_transpose_addition_lower_bound [Fintype ο] :
    Statements.FusionTransposeAdditionLowerBound (ο := ο) (τ := τ) := by
  intro row ε hrow hε values count trace hcomplete
  apply coordinate_pair_addition_lower_bound values count trace
  rintro ⟨part, output⟩
  obtain ⟨t, ht⟩ := hrow output
  have hforms := fusion_transpose_pair_forms row ε t
  cases part
  · obtain ⟨value, hv, hm⟩ := hcomplete (1, t)
    rw [hforms.2.1, ht] at hm
    exact ⟨value, hv, (form_multiple_nonzero_scale (-ε t) (neg_ne_zero.mpr (hε t)) _ _).mp hm⟩
  · obtain ⟨value, hv, hm⟩ := hcomplete (0, t)
    rw [hforms.1, ht] at hm
    exact ⟨value, hv, (form_multiple_nonzero_scale (ε t) (hε t) _ _).mp hm⟩

end MachineProofs.Arithmetic.Proofs
