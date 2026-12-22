module

public import specs.Arithmetic.LinearMatrixPrograms
public import proofs.Arithmetic.LinearFormCombinations

/-! Proofs of the actual matrix-program minimum statements
in `specs/Arithmetic/LinearMatrixPrograms.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v w
variable {ι : Type v} [Fintype ι] {ο : Type w}

theorem linear_matrix_form_evaluation : Statements.LinearMatrixFormEvaluation (ι := ι) (ο := ο) := by
  intro matrix x output
  simp [linearMatrixForm, Matrix.mulVec, dotProduct, smul_eq_mul]

theorem linear_matrix_program_exists [Fintype ο] : Statements.LinearMatrixProgramExists (ι := ι) (ο := ο) := by
  classical
  intro matrix
  obtain ⟨values, htrace, hretain, hcomplete⟩ := linear_form_program_combination_batch
    (linearInputForms (ι := ι)) linearInputForms 0 LinearFormProgram.start
    (Finset.univ : Finset ο) (fun _ => Finset.univ : ο → Finset ι)
    (fun _ i => LinearMap.proj i) (fun o i => matrix o i) (by
      intro o ho i hi
      simp [linearInputForms])
  refine ⟨values, ?_, fun output => hcomplete output (Finset.mem_univ _)⟩
  simpa using htrace

theorem linear_matrix_minimum_attained [Fintype ο] : Statements.LinearMatrixMinimumAttained (ι := ι) (ο := ο) := by
  intro matrix
  have hnonempty : {count : ℕ | LinearMatrixProgram matrix count}.Nonempty :=
    ⟨_, linear_matrix_program_exists matrix⟩
  exact csInf_mem hnonempty

theorem linear_matrix_minimum_le : Statements.LinearMatrixMinimumLe (ι := ι) (ο := ο) := by
  intro matrix count hprogram
  exact csInf_le' hprogram

end MachineProofs.Arithmetic.Proofs
