module

public import specs.Arithmetic.LinearMatrixTransposition
public import proofs.Arithmetic.LinearTraceGraphs

/-! Proofs of the cited minimum-addition transposition
principle in `specs/Arithmetic/LinearMatrixTransposition.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] {ο : Type w} [Fintype ο]

omit [Fintype ι] [Fintype ο] in
theorem kkb_direct_matrix_acyclic : Statements.KKBDirectMatrixAcyclic (R := R) (ι := ι) (ο := ο) := by
  intro matrix
  let level : ι ⊕ ο → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hstep (a b : ι ⊕ ο) (h : kkbDirectMatrixWeights matrix a b ≠ 0) : level a < level b := by
    cases a <;> cases b <;> simp_all [kkbDirectMatrixWeights, level]
  have hpath (a b : ι ⊕ ο) (h : Relation.TransGen (fun a b => kkbDirectMatrixWeights matrix a b ≠ 0) a b) :
      level a < level b := by
    induction h with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact lt_trans ih (hstep _ _ h)
  intro vertex hcycle
  exact (lt_irrefl (level vertex)) (hpath vertex vertex hcycle)

theorem kkb_direct_matrix_path_matrix : Statements.KKBDirectMatrixPathMatrix (R := R) (ι := ι) (ο := ο) := by
  classical
  intro matrix
  have hacyclic := kkb_direct_matrix_acyclic matrix
  funext o i
  change linearGraphPathCoefficient (kkbDirectMatrixWeights matrix) (.inl i) (.inr o) = matrix o i
  have hinput (j : ι) : (.inl j : ι ⊕ ο) ∈ linearGraphInputs (kkbDirectMatrixWeights matrix) := by
    simp [linearGraphInputs, kkbDirectMatrixWeights]
  have hcoefficient (j : ι) :
      linearGraphPathCoefficient (kkbDirectMatrixWeights matrix) (.inl i) (.inl j) = if i = j then 1 else 0 := by
    simpa using linear_graph_input_path_coefficient (kkbDirectMatrixWeights matrix) hacyclic (.inl j) (.inl i) (hinput j)
  rw [linear_graph_path_coefficient_recurrence (kkbDirectMatrixWeights matrix) hacyclic]
  simp [Fintype.sum_sum_type, kkbDirectMatrixWeights, hcoefficient]

theorem kkb_direct_matrix_endpoints : Statements.KKBDirectMatrixEndpoints (R := R) (ι := ι) (ο := ο) := by
  classical
  intro matrix hrows hcolumns
  let inputMap : ι → {vertex // vertex ∈ linearGraphInputs (kkbDirectMatrixWeights matrix)} :=
    fun i => ⟨.inl i, by simp [linearGraphInputs, kkbDirectMatrixWeights]⟩
  let outputMap : ο → {vertex // vertex ∈ linearGraphOutputs (kkbDirectMatrixWeights matrix)} :=
    fun o => ⟨.inr o, by simp [linearGraphOutputs, kkbDirectMatrixWeights]⟩
  have hinjective : Function.Injective inputMap := by
    intro a b h
    exact Sum.inl_injective (congrArg Subtype.val h)
  have houtjective : Function.Injective outputMap := by
    intro a b h
    exact Sum.inr_injective (congrArg Subtype.val h)
  have hsurjective : Function.Surjective inputMap := by
    rintro ⟨vertex, hvertex⟩
    cases vertex with
    | inl i => exact ⟨i, Subtype.ext rfl⟩
    | inr o =>
      obtain ⟨i, hi⟩ := hrows o
      have hz := (Finset.mem_filter.mp hvertex).2 (Sum.inl i)
      exact (hi hz).elim
  have houtsurjective : Function.Surjective outputMap := by
    rintro ⟨vertex, hvertex⟩
    cases vertex with
    | inr o => exact ⟨o, Subtype.ext rfl⟩
    | inl i =>
      obtain ⟨o, ho⟩ := hcolumns i
      have hz := (Finset.mem_filter.mp hvertex).2 (Sum.inr o)
      exact (ho hz).elim
  exact ⟨Equiv.ofBijective inputMap ⟨hinjective, hsurjective⟩,
    Equiv.ofBijective outputMap ⟨houtjective, houtsurjective⟩, fun _ => rfl, fun _ => rfl⟩

theorem kkb_graph_program_exists : Statements.KKBGraphProgramExists (R := R) (ι := ι) (ο := ο) := by
  classical
  intro matrix hrows hcolumns
  obtain ⟨input, output, hinput, houtput⟩ := kkb_direct_matrix_endpoints matrix hrows hcolumns
  let weight := kkbDirectMatrixWeights matrix
  have hcount : ((linearGraphAdditions weight).toNat : ℤ) = linearGraphAdditions weight :=
    Int.toNat_of_nonneg (linear_graph_additions_nonnegative weight)
  refine ⟨(linearGraphAdditions weight).toNat, ι ⊕ ο, inferInstance, weight,
    kkb_direct_matrix_acyclic matrix, input, output, ?_, hcount.symm⟩
  simpa only [hinput, houtput] using kkb_direct_matrix_path_matrix matrix

theorem kkb_graph_program_transpose : Statements.KKBGraphProgramTranspose (R := R) (ι := ι) (ο := ο) := by
  classical
  intro matrix count hgraph
  rcases hgraph with ⟨V, finite, weight, hacyclic, input, output, hmatrix, hcount⟩
  let : Fintype V := finite
  let input' : ο ≃ {vertex // vertex ∈ linearGraphInputs (Function.swap weight)} :=
    output.trans (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
  let output' : ι ≃ {vertex // vertex ∈ linearGraphOutputs (Function.swap weight)} :=
    input.trans (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
  have hnonnegative := linear_graph_additions_nonnegative (Function.swap weight)
  have hcast : ((linearGraphAdditions (Function.swap weight)).toNat : ℤ) = linearGraphAdditions (Function.swap weight) :=
    Int.toNat_of_nonneg hnonnegative
  refine ⟨(linearGraphAdditions (Function.swap weight)).toNat, ?_, ?_⟩
  · refine ⟨V, finite, Function.swap weight, (linear_graph_transpose_acyclic weight).mpr hacyclic,
      input', output', ?_, hcast.symm⟩
    change linearGraphPathMatrix (Function.swap weight) (fun o => (output o).val) (fun i => (input i).val) = matrix.transpose
    rw [linear_graph_path_matrix_transpose, hmatrix]
    rfl
  · have hi : (linearGraphInputs weight).card = Fintype.card ι := by
      simpa using (Fintype.card_congr input).symm
    have ho : (linearGraphOutputs weight).card = Fintype.card ο := by
      simpa using (Fintype.card_congr output).symm
    rw [hcast, linear_graph_transpose_additions, hi, ho, hcount]

omit [Fintype ο] in
theorem kkb_graph_program_trace : Statements.KKBGraphProgramTrace (ι := ι) (ο := ο) := by
  intro matrix count hgraph
  rcases hgraph with ⟨V, finite, weight, hacyclic, input, output, hmatrix, hcount⟩
  let : Fintype V := finite
  obtain ⟨traceCount, htrace, htraceCount⟩ :=
    linear_graph_matrix_program weight hacyclic input (fun o => (output o).val)
  rw [hmatrix] at htrace
  have heq : traceCount = count := by omega
  exact heq ▸ htrace

theorem linear_matrix_program_kkb_graph : Statements.LinearMatrixProgramKKBGraph (ι := ι) (ο := ο) := by
  classical
  intro matrix hrows hcolumns count htrace
  obtain ⟨graph, selected, _, hmatrix, hcount⟩ := linear_matrix_program_graph matrix hrows count htrace
  have hused : ∀ i, ∃ o, linearGraphPathCoefficient graph.weight (graph.input i).val (selected o) ≠ 0 := by
    intro i
    obtain ⟨o, ho⟩ := hcolumns i
    exact ⟨o, by simpa only [← hmatrix, linearGraphPathMatrix] using ho⟩
  obtain ⟨input', output', hacyclic, _, _, hmatrix', hadd, _⟩ :=
    linear_graph_normalize_outputs graph.weight graph.acyclic graph.input selected hused
  let copied := linearGraphLeafCopyWeights graph.weight selected
  let active := linearGraphOutputAncestors copied (linearGraphRequestedVertices (Sum.inr : ο → graph.Vertex ⊕ ο))
  let normalized := linearGraphRestrictedWeights copied active
  have hnonnegative : 0 ≤ linearGraphAdditions normalized := linear_graph_additions_nonnegative normalized
  have hcast : ((linearGraphAdditions normalized).toNat : ℤ) = linearGraphAdditions normalized :=
    Int.toNat_of_nonneg hnonnegative
  refine ⟨(linearGraphAdditions normalized).toNat, ?_, ?_⟩
  · exact ⟨_, inferInstance, normalized, hacyclic, input', output', hmatrix'.trans hmatrix, hcast.symm⟩
  · have hle : ((linearGraphAdditions normalized).toNat : ℤ) ≤ (count : ℤ) := by
      rw [hcast]
      exact hadd.trans hcount
    exact_mod_cast hle

theorem kkb_graph_minimum_attained : Statements.KKBGraphMinimumAttained (R := R) (ι := ι) (ο := ο) := by
  intro matrix hrows hcolumns
  obtain ⟨count, hgraph⟩ := kkb_graph_program_exists matrix hrows hcolumns
  have hnonempty : {count : ℕ | KKBMatrixGraphProgram matrix count}.Nonempty := ⟨count, hgraph⟩
  exact csInf_mem (α := ℕ) hnonempty

theorem kkb_graph_minimum_eq_trace : Statements.KKBGraphMinimumEqTrace (ι := ι) (ο := ο) := by
  intro matrix hrows hcolumns
  obtain ⟨count, hgraph, hle⟩ :=
    linear_matrix_program_kkb_graph matrix hrows hcolumns _ (linear_matrix_minimum_attained matrix)
  apply Nat.le_antisymm
  · exact (csInf_le' (α := ℕ) hgraph).trans hle
  · exact linear_matrix_minimum_le matrix _
      (kkb_graph_program_trace matrix _ (kkb_graph_minimum_attained matrix hrows hcolumns))

theorem linear_matrix_transpose_minimum_le : Statements.LinearMatrixTransposeMinimumLe (ι := ι) (ο := ο) := by
  intro matrix hrows hcolumns
  exact linear_matrix_program_transpose_bound matrix hrows hcolumns _ (linear_matrix_minimum_attained matrix)

theorem linear_matrix_transpose_minimum : Statements.LinearMatrixTransposeMinimum (ι := ι) (ο := ο) := by
  intro matrix hrows hcolumns
  have hforward := linear_matrix_transpose_minimum_le matrix hrows hcolumns
  have hreverse := linear_matrix_transpose_minimum_le matrix.transpose hcolumns hrows
  simp only [Matrix.transpose_transpose] at hreverse
  linarith

theorem linear_matrix_minimum_difference : Statements.LinearMatrixMinimumDifference (ι := ι) (ο := ο) := by
  intro matrix hrows hcolumns
  rw [linear_matrix_transpose_minimum matrix hrows hcolumns]
  ring

theorem linear_matrix_transpose_program : Statements.LinearMatrixTransposeProgram (ι := ι) (ο := ο) := by
  intro matrix hrows hcolumns count hprogram
  exact ⟨linearMatrixAdditionMinimum matrix.transpose, linear_matrix_minimum_attained matrix.transpose,
    linear_matrix_program_transpose_bound matrix hrows hcolumns count hprogram⟩

theorem kkb_graph_transpose_minimum : Statements.KKBGraphTransposeMinimum (R := R) (ι := ι) (ο := ο) := by
  intro matrix hrows hcolumns
  obtain ⟨forward, hforward, hforwardCount⟩ :=
    kkb_graph_program_transpose matrix _ (kkb_graph_minimum_attained matrix hrows hcolumns)
  obtain ⟨backward, hbackward, hbackwardCount⟩ :=
    kkb_graph_program_transpose matrix.transpose _ (kkb_graph_minimum_attained matrix.transpose hcolumns hrows)
  have hf : (kkbGraphAdditionMinimum matrix.transpose : ℤ) ≤ (forward : ℤ) := by
    exact_mod_cast (csInf_le' (α := ℕ) hforward)
  have hb : (kkbGraphAdditionMinimum matrix : ℤ) ≤ (backward : ℤ) := by
    simpa only [Matrix.transpose_transpose] using
      (show (kkbGraphAdditionMinimum matrix.transpose.transpose : ℤ) ≤ (backward : ℤ) by
        exact_mod_cast (csInf_le' (α := ℕ) hbackward))
  linarith

end MachineProofs.Arithmetic.Proofs
