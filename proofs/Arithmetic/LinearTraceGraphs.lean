module

public import specs.Arithmetic.LinearTraceGraphs
public import proofs.Arithmetic.LinearFormGraphSteps
public import proofs.Arithmetic.LinearGraphOutputNormalization
public import proofs.Arithmetic.LinearMatrixPrograms

/-! Proofs of the source arbitrary-trace conversion and
transpose inequality in `specs/Arithmetic/LinearTraceGraphs.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v w
variable {ι : Type v} [Fintype ι] {ο : Type w}

theorem linear_matrix_form_basis : Statements.LinearMatrixFormBasis (ι := ι) (ο := ο) := by
  classical
  intro matrix output input
  rw [linear_matrix_form_evaluation]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem linear_matrix_row_form_nonzero : Statements.LinearMatrixRowFormNonzero (ι := ι) (ο := ο) := by
  classical
  intro matrix output hrow hzero
  obtain ⟨input, hnonzero⟩ := hrow
  have he := congrArg (fun form : (ι → ℝ) →ₗ[ℝ] ℝ => form (Pi.single input 1)) hzero
  rw [linear_matrix_form_basis] at he
  exact hnonzero he

theorem linear_form_trace_graph : Statements.LinearFormTraceGraph (ι := ι) := by
  intro values count trace
  induction trace with
  | start =>
    obtain ⟨graph, hvalues, hcost⟩ := linear_form_graph_base (ι := ι)
    exact ⟨graph, hvalues, by simp [hcost]⟩
  | @copy values count previous value hv ih =>
    obtain ⟨graph, hvalues, hcost⟩ := ih
    exact ⟨graph, (linear_form_graph_realizes_append graph values value).mpr
      ⟨hvalues, hvalues value hv⟩, hcost⟩
  | @scale values count previous scalar value hv ih =>
    obtain ⟨graph, hvalues, hcost⟩ := ih
    obtain ⟨extended, hnew, hequal⟩ := linear_form_graph_scale graph values scalar value hvalues hv
    exact ⟨extended, hnew, hequal.trans_le hcost⟩
  | @zero values count previous ih =>
    obtain ⟨graph, hvalues, hcost⟩ := ih
    exact ⟨graph, (linear_form_graph_realizes_append graph values 0).mpr
      ⟨hvalues, Or.inl rfl⟩, hcost⟩
  | @add values count previous left right hl hr ih =>
    obtain ⟨graph, hvalues, hcost⟩ := ih
    obtain ⟨extended, hnew, hbound⟩ := linear_form_graph_add graph values left right hvalues hl hr
    refine ⟨extended, hnew, ?_⟩
    push_cast
    linarith
  | @subtract values count previous left right hl hr ih =>
    obtain ⟨graph, hvalues, hcost⟩ := ih
    obtain ⟨extended, hnew, hbound⟩ := linear_form_graph_subtract graph values left right hvalues hl hr
    refine ⟨extended, hnew, ?_⟩
    push_cast
    linarith

theorem linear_matrix_program_graph : Statements.LinearMatrixProgramGraph (ι := ι) (ο := ο) := by
  classical
  intro matrix hrows count hprogram
  obtain ⟨values, htrace, hcomplete⟩ := hprogram
  obtain ⟨graph, hvalues, hcost⟩ := linear_form_trace_graph values count htrace
  have hcontains (output : ο) : graph.Contains (linearMatrixForm matrix output) :=
    (hvalues _ (hcomplete output)).resolve_left (linear_matrix_row_form_nonzero matrix output (hrows output))
  choose selected hselected using hcontains
  refine ⟨graph, selected, hselected, ?_, hcost⟩
  funext output input
  have hrow : linearMatrixForm (linearGraphPathMatrix graph.weight (fun i => (graph.input i).val) selected) output =
      linearMatrixForm matrix output :=
    (linear_form_graph_path_form graph (selected output)).symm.trans (hselected output)
  have he := congrArg (fun form : (ι → ℝ) →ₗ[ℝ] ℝ => form (Pi.single input 1)) hrow
  rw [linear_matrix_form_basis (linearGraphPathMatrix graph.weight (fun i => (graph.input i).val) selected) output input,
    linear_matrix_form_basis matrix output input] at he
  exact he

theorem linear_matrix_program_transpose_bound [Fintype ο] :
    Statements.LinearMatrixProgramTransposeBound (ι := ι) (ο := ο) := by
  intro matrix hrows hcolumns count hprogram
  obtain ⟨graph, selected, hforms, hmatrix, hcost⟩ := linear_matrix_program_graph matrix hrows count hprogram
  have hused (i : ι) : ∃ o : ο,
      linearGraphPathCoefficient graph.weight (graph.input i).val (selected o) ≠ 0 := by
    obtain ⟨o, ho⟩ := hcolumns i
    have hentry := congrFun (congrFun hmatrix o) i
    change linearGraphPathCoefficient graph.weight (graph.input i).val (selected o) = matrix o i at hentry
    exact ⟨o, by rw [hentry]; exact ho⟩
  have hbound := linear_graph_normalized_transpose_minimum_bound graph.weight graph.acyclic graph.input selected hused
  rw [hmatrix] at hbound
  change linearGraphAdditions graph.weight ≤ (count : ℤ) at hcost
  linarith

end MachineProofs.Arithmetic.Proofs
