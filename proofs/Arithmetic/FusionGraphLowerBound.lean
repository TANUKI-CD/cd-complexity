module

public import specs.Arithmetic.FusionGraphLowerBound
public import proofs.Arithmetic.LinearGraphFormPrograms
public import proofs.Arithmetic.FusionOutputMatrix

/-! Proof of the source fusion bound for weighted graph
algorithms in `specs/Arithmetic/FusionGraphLowerBound.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v w z

theorem fusion_graph_output_addition_lower_bound {V : Type v} [Fintype V]
    {ο : Type w} [Fintype ο] [DecidableEq ο] {τ : Type z} [Fintype τ] :
    Statements.FusionGraphOutputAdditionLowerBound (V := V) (ο := ο) (τ := τ) := by
  classical
  intro row ε hrow hε weight hacyclic input output hmatrix
  let reversedInput : (Bool × ο) ≃ {vertex // vertex ∈ linearGraphInputs (Function.swap weight)} :=
    output.trans (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
  obtain ⟨values, count, htrace, hcount, hretain, hvertices⟩ :=
    linear_graph_vertex_form_program (Function.swap weight)
      ((linear_graph_transpose_acyclic weight).mpr hacyclic) reversedInput
  have hforms (column : Fin 3 × τ) :
      linearGraphVertexForm (Function.swap weight) (fun o => (reversedInput o).val) (input column).val =
        fusionTransposeForm row ε column := by
    unfold linearGraphVertexForm fusionTransposeForm
    apply Finset.sum_congr rfl
    intro o ho
    rw [linear_graph_path_coefficient_transpose]
    have hentry := congrFun (congrFun hmatrix o) column
    change linearGraphPathCoefficient weight (input column).val (output o).val = _ at hentry
    change linearGraphPathCoefficient weight (input column).val (output o).val • LinearMap.proj o = _
    rw [hentry]
  have hcomplete : ∀ column : Fin 3 × τ, ∃ value ∈ values,
      formMultiple (fusionTransposeForm row ε column) value := by
    intro column
    refine ⟨_, hvertices (input column).val, ?_⟩
    rw [hforms]
    exact ⟨1, by simp⟩
  have hlower := fusion_transpose_addition_lower_bound row ε hrow hε values count htrace hcomplete
  have hinputs : (linearGraphInputs weight).card = 3 * Fintype.card τ := by
    simpa using (Fintype.card_congr input).symm
  have houtputs : (linearGraphOutputs weight).card = 2 * Fintype.card ο := by
    simpa using (Fintype.card_congr output).symm
  have hbound : ((2 * Fintype.card ο : ℕ) : ℤ) ≤ (count : ℤ) := Int.ofNat_le.mpr hlower
  rw [hcount, linear_graph_transpose_additions weight, hinputs, houtputs] at hbound
  push_cast at hbound ⊢
  linarith

end MachineProofs.Arithmetic.Proofs
