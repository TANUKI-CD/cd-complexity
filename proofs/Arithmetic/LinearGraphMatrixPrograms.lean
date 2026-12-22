module

public import specs.Arithmetic.LinearGraphMatrixPrograms
public import proofs.Arithmetic.LinearGraphFormPrograms
public import proofs.Arithmetic.LinearMatrixPrograms

/-! Proofs of the source graph-to-matrix trace and transpose
count statements in `specs/Arithmetic/LinearGraphMatrixPrograms.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v w z
variable {V : Type v} [Fintype V] {ι : Type w} [Fintype ι] {ο : Type z}

theorem linear_graph_matrix_program : Statements.LinearGraphMatrixProgram (V := V) (ι := ι) (ο := ο) := by
  intro weight hacyclic input output
  obtain ⟨values, count, htrace, hcount, hretain, hvertices⟩ :=
    linear_graph_vertex_form_program weight hacyclic input
  exact ⟨count, ⟨values, htrace, fun o => hvertices (output o)⟩, hcount⟩

theorem linear_graph_matrix_minimum_bound : Statements.LinearGraphMatrixMinimumBound (V := V) (ι := ι) (ο := ο) := by
  intro weight hacyclic input output
  obtain ⟨count, hprogram, hcount⟩ := linear_graph_matrix_program weight hacyclic input output
  have hbound := linear_matrix_minimum_le _ count hprogram
  exact hcount ▸ Int.ofNat_le.mpr hbound

theorem linear_graph_transposed_matrix_program [Fintype ο] :
    Statements.LinearGraphTransposedMatrixProgram (V := V) (ι := ι) (ο := ο) := by
  classical
  intro weight hacyclic input output matrix hmatrix
  let reversedInput : ο ≃ {vertex // vertex ∈ linearGraphInputs (Function.swap weight)} :=
    output.trans (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
  obtain ⟨count, hprogram, hcount⟩ := linear_graph_matrix_program (Function.swap weight)
    ((linear_graph_transpose_acyclic weight).mpr hacyclic) reversedInput (fun i => (input i).val)
  have htranspose : linearGraphPathMatrix (Function.swap weight) (fun o => (reversedInput o).val)
      (fun i => (input i).val) = matrix.transpose := by
    change linearGraphPathMatrix (Function.swap weight) (fun o => (output o).val)
      (fun i => (input i).val) = matrix.transpose
    rw [linear_graph_path_matrix_transpose, hmatrix]
    rfl
  have hinputs : (linearGraphInputs weight).card = Fintype.card ι := by
    simpa using (Fintype.card_congr input).symm
  have houtputs : (linearGraphOutputs weight).card = Fintype.card ο := by
    simpa using (Fintype.card_congr output).symm
  rw [htranspose] at hprogram
  rw [linear_graph_transpose_additions weight, hinputs, houtputs] at hcount
  exact ⟨count, hprogram, hcount⟩

theorem linear_graph_transpose_matrix_minimum_bound [Fintype ο] :
    Statements.LinearGraphTransposeMatrixMinimumBound (V := V) (ι := ι) (ο := ο) := by
  intro weight hacyclic input output matrix hmatrix
  obtain ⟨count, hprogram, hcount⟩ :=
    linear_graph_transposed_matrix_program weight hacyclic input output matrix hmatrix
  have hbound := linear_matrix_minimum_le _ count hprogram
  exact hcount ▸ Int.ofNat_le.mpr hbound

end MachineProofs.Arithmetic.Proofs
