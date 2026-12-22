module

public import specs.Arithmetic.LinearGraphFormPrograms
public import proofs.Arithmetic.LinearGraphVertexCounts
public import proofs.Arithmetic.LinearFormCombinations

/-! Proofs of the graph-to-program compilation statements
in `specs/Arithmetic/LinearGraphFormPrograms.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v w z
variable {V : Type v} [Fintype V]

theorem linear_graph_predecessor_sum {W : Type z} [AddCommGroup W] [Module ℝ W] :
    Statements.LinearGraphPredecessorSum (V := V) (W := W) := by
  classical
  intro weight form vertex
  unfold linearGraphPredecessors
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro predecessor hp
  by_cases hzero : weight predecessor vertex = 0 <;> simp [hzero]

theorem linear_graph_form_program {W : Type z} [AddCommGroup W] [Module ℝ W] :
    Statements.LinearGraphFormProgram (V := V) (W := W) := by
  classical
  intro weight hacyclic form hrec initial hinput
  have hstages (k : ℕ) : ∃ values : List W,
      LinearFormProgram initial values (∑ vertex ∈ linearGraphStage weight k, linearGraphVertexAdditions weight vertex) ∧
      initial ⊆ values ∧ ∀ vertex ∈ linearGraphStage weight k, form vertex ∈ values := by
    induction k with
    | zero =>
      refine ⟨initial, ?_, List.Subset.refl _, ?_⟩
      · simpa [linearGraphStage] using (LinearFormProgram.start (initial := initial))
      · simp [linearGraphStage]
    | succ k ih =>
      obtain ⟨values, htrace, hretain, havailable⟩ := ih
      obtain ⟨final, hfinal, hretainFinal, hrows⟩ := linear_form_program_combination_batch
        initial values (∑ vertex ∈ linearGraphStage weight k, linearGraphVertexAdditions weight vertex) htrace
        (linearGraphLayer weight k) (linearGraphPredecessors weight) (fun _ predecessor => form predecessor)
        (fun vertex predecessor => weight predecessor vertex) (by
          intro vertex hv predecessor hp
          have hlevel := (Finset.mem_filter.mp hv).2
          have hedge := (Finset.mem_filter.mp hp).2
          apply havailable predecessor
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, by
            rw [← hlevel]
            exact linear_graph_level_strict weight hacyclic predecessor vertex hedge⟩)
      have hpartition := linear_graph_stage_successor weight k
      have hcount :
          (∑ vertex ∈ linearGraphStage weight (k + 1), linearGraphVertexAdditions weight vertex) =
          (∑ vertex ∈ linearGraphStage weight k, linearGraphVertexAdditions weight vertex) +
          ∑ vertex ∈ linearGraphLayer weight k, linearGraphVertexAdditions weight vertex := by
        rw [hpartition.1, Finset.sum_union hpartition.2]
      refine ⟨final, ?_, List.Subset.trans hretain hretainFinal, ?_⟩
      · rw [hcount]
        exact hfinal
      · intro vertex hv
        rw [hpartition.1] at hv
        rcases Finset.mem_union.mp hv with hprevious | hnew
        · exact hretainFinal (havailable vertex hprevious)
        · by_cases hsource : vertex ∈ linearGraphInputs weight
          · exact hretainFinal (hretain (hinput vertex hsource))
          · have hvalue := hrows vertex hnew
            rw [linear_graph_predecessor_sum, ← hrec vertex hsource] at hvalue
            exact hvalue
  obtain ⟨final, hfinal, hretain, hvertices⟩ := hstages (Fintype.card V)
  rw [linear_graph_stage_exhaustive weight hacyclic] at hfinal hvertices
  exact ⟨final, _, hfinal, linear_graph_vertex_addition_sum weight, hretain,
    fun vertex => hvertices vertex (Finset.mem_univ _)⟩

theorem linear_graph_vertex_form_input {ι : Type w} [Fintype ι] :
    Statements.LinearGraphVertexFormInput (V := V) (ι := ι) := by
  classical
  intro weight hacyclic input hinjective hinput i
  apply LinearMap.ext
  intro x
  simp only [linearGraphVertexForm, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  simp_rw [linear_graph_input_path_coefficient weight hacyclic (input i) _ (hinput i)]
  simp [hinjective.eq_iff]

theorem linear_graph_vertex_form_recursion {ι : Type w} [Fintype ι] :
    Statements.LinearGraphVertexFormRecursion (V := V) (ι := ι) := by
  classical
  intro weight hacyclic input hinput vertex hnotinput
  have hcoef (i : ι) : linearGraphPathCoefficient weight (input i) vertex =
      ∑ predecessor : V, linearGraphPathCoefficient weight (input i) predecessor * weight predecessor vertex := by
    have hne : input i ≠ vertex := by
      intro he
      exact hnotinput (he ▸ hinput i)
    rw [linear_graph_path_coefficient_recurrence weight hacyclic]
    simp [hne]
  apply LinearMap.ext
  intro x
  simp only [linearGraphVertexForm, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  simp_rw [hcoef, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro predecessor hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem linear_graph_vertex_form_program {ι : Type w} [Fintype ι] :
    Statements.LinearGraphVertexFormProgram (V := V) (ι := ι) := by
  classical
  intro weight hacyclic input
  have hinjective : Function.Injective (fun i => (input i).val) :=
    Subtype.val_injective.comp input.injective
  have hinput (i : ι) : (input i).val ∈ linearGraphInputs weight := (input i).property
  apply linear_graph_form_program weight hacyclic (linearGraphVertexForm weight (fun i => (input i).val))
    (linear_graph_vertex_form_recursion weight hacyclic _ hinput) linearInputForms
  intro source hs
  obtain ⟨i, hi⟩ := input.surjective ⟨source, hs⟩
  have hval : (input i).val = source := congrArg Subtype.val hi
  rw [← hval, linear_graph_vertex_form_input weight hacyclic _ hinjective hinput]
  simp [linearInputForms]

end MachineProofs.Arithmetic.Proofs
