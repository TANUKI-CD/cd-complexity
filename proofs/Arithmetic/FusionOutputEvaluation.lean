module

public import specs.Arithmetic.FusionOutputEvaluation
public import Mathlib.Tactic

/-! Proof of the source forward fusion matrix semantics in
`specs/Arithmetic/FusionOutputEvaluation.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v w
variable {ο : Type v} [DecidableEq ο] {τ : Type w} [Fintype τ]

theorem fusion_output_matrix_evaluation : Statements.FusionOutputMatrixEvaluation (ο := ο) (τ := τ) := by
  intro row ε products output
  constructor <;> unfold Matrix.mulVec dotProduct fusionRealOutputValue
  all_goals
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    repeat rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro term hterm
    by_cases he : row term = output
    · simp [fusionOutputMatrix, fusionOutputWeight, he, Fin.sum_univ_succ]
      all_goals ring
    · simp [fusionOutputMatrix, he, Ne.symm he]

end MachineProofs.Arithmetic.Proofs
