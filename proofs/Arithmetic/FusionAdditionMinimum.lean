module

public import specs.Arithmetic.FusionAdditionMinimum
public import proofs.Arithmetic.LinearMatrixTransposition
public import proofs.Arithmetic.FusionTransposePrograms

/-! Proofs of the source unrestricted fusion output minimum
in `specs/Arithmetic/FusionAdditionMinimum.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v w
variable {ο : Type v} [Fintype ο] [DecidableEq ο] {τ : Type w} [Fintype τ]

theorem fusion_output_addition_minimum : Statements.FusionOutputAdditionMinimum (ο := ο) (τ := τ) := by
  intro row ε hrow hε
  have hnonzero := fusion_output_no_zero_rows_columns row ε hrow hε
  have hdual := linear_matrix_transpose_minimum (fusionOutputMatrix row ε) hnonzero.1 hnonzero.2
  rw [fusion_transpose_addition_minimum row ε hrow hε] at hdual
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hdual
  apply Int.ofNat_inj.mp
  push_cast at hdual ⊢
  linarith

theorem fusion_output_program_lower_bound : Statements.FusionOutputProgramLowerBound (ο := ο) (τ := τ) := by
  intro row ε hrow hε count hprogram
  rw [← fusion_output_addition_minimum row ε hrow hε]
  exact linear_matrix_minimum_le _ count hprogram

end MachineProofs.Arithmetic.Proofs
