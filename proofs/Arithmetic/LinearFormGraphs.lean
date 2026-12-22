module

public import specs.Arithmetic.LinearFormGraphs
public import proofs.Arithmetic.LinearGraphInstructionWeights
public import proofs.Arithmetic.LinearGraphFormPrograms

/-! Proofs of the source graph-representation statements
in `specs/Arithmetic/LinearFormGraphs.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v
variable {ι : Type v} [Fintype ι]

theorem linear_form_graph_path_form : Statements.LinearFormGraphPathForm (ι := ι) := by
  classical
  intro graph vertex
  have hinjective : Function.Injective (fun i => (graph.input i).val) :=
    Subtype.val_injective.comp graph.input.injective
  have hinput (i : ι) : (graph.input i).val ∈ linearGraphInputs graph.weight := (graph.input i).property
  induction vertex using (linear_graph_predecessors_well_founded graph.weight graph.acyclic).induction with
  | h vertex ih =>
    by_cases hsource : vertex ∈ linearGraphInputs graph.weight
    · obtain ⟨i, hi⟩ := graph.input.surjective ⟨vertex, hsource⟩
      have hval : (graph.input i).val = vertex := congrArg Subtype.val hi
      rw [← hval, graph.input_form,
        linear_graph_vertex_form_input graph.weight graph.acyclic _ hinjective hinput]
    · rw [graph.recursion vertex hsource,
        linear_graph_vertex_form_recursion graph.weight graph.acyclic _ hinput vertex hsource]
      apply Finset.sum_congr rfl
      intro predecessor hp
      by_cases hzero : graph.weight predecessor vertex = 0
      · simp [hzero]
      · rw [ih predecessor hzero]

theorem linear_form_graph_base : Statements.LinearFormGraphBase (ι := ι) := by
  classical
  let graph : LinearFormGraph ι := {
    Vertex := ι
    vertexFintype := inferInstance
    weight := fun _ _ => 0
    acyclic := by
      intro vertex hreach
      have hnone : ∀ {a b : ι}, Relation.TransGen (fun _ _ : ι => (0 : ℝ) ≠ 0) a b → False := by
        intro a b hr
        induction hr with
        | single hedge => exact hedge rfl
        | tail hreach hedge ih => exact ih
      exact hnone hreach
    input := {
      toFun := fun i => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    form := fun i => LinearMap.proj i
    input_form := fun _ => rfl
    recursion := by
      intro vertex hnotsource
      exact (hnotsource (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩)).elim }
  refine ⟨graph, ?_, ?_⟩
  · intro value hv
    simp only [linearInputForms, List.mem_cons, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at hv
    rcases hv with hzero | ⟨i, hi⟩
    · exact Or.inl hzero
    · exact Or.inr ⟨i, hi⟩
  · change linearGraphAdditions (fun _ _ : ι => (0 : ℝ)) = 0
    simp [linearGraphAdditions, linearGraphEdges, linearGraphInputs]

theorem linear_form_graph_realizes_append : Statements.LinearFormGraphRealizesAppend (ι := ι) := by
  intro graph values value
  constructor
  · intro h
    exact ⟨fun old ho => h old (List.mem_append_left _ ho), h value (by simp)⟩
  · rintro ⟨hvalues, hvalue⟩ target ht
    rcases List.mem_append.mp ht with hold | hnew
    · exact hvalues target hold
    · have he := List.mem_singleton.mp hnew
      exact he ▸ hvalue

theorem linear_form_graph_sink : Statements.LinearFormGraphSink (ι := ι) := by
  intro graph incoming hnonzero
  obtain ⟨input', hinput⟩ := linear_graph_sink_input_indexing graph.weight incoming hnonzero graph.input
  let extended : LinearFormGraph ι := {
    Vertex := graph.Vertex ⊕ Unit
    vertexFintype := inferInstance
    weight := linearGraphSinkWeights graph.weight incoming
    acyclic := linear_graph_sink_acyclic graph.weight incoming graph.acyclic
    input := input'
    form := linearGraphSinkForms incoming graph.form
    input_form := by
      intro i
      rw [hinput i]
      exact graph.input_form i
    recursion := linear_graph_sink_form_recursion graph.weight incoming graph.form graph.recursion }
  refine ⟨extended, linear_graph_sink_additions graph.weight incoming,
    (fun vertex => ⟨Sum.inl vertex, rfl⟩), ⟨Sum.inr (), rfl⟩⟩

end MachineProofs.Arithmetic.Proofs
