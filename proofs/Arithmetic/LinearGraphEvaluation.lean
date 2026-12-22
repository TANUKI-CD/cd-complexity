module

public import specs.Arithmetic.LinearGraphEvaluation
public import proofs.Arithmetic.LinearGraphPathRecurrence

/-! Proofs of the source recursive evaluation and associated
matrix statements in `specs/Arithmetic/LinearGraphEvaluation.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

theorem linear_graph_predecessors_well_founded : Statements.LinearGraphPredecessorsWellFounded (R := R) (V := V) := by
  intro weight hacyclic
  let reach := Relation.TransGen (fun predecessor vertex => weight predecessor vertex ≠ 0)
  have : IsTrans V reach := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl reach := ⟨hacyclic⟩
  exact (Finite.wellFounded_of_trans_of_irrefl reach).mono (fun _ _ h => Relation.TransGen.single h)

theorem linear_graph_input_path_coefficient : Statements.LinearGraphInputPathCoefficient (R := R) (V := V) := by
  classical
  intro weight hacyclic source start hsource
  have hzero : ∀ predecessor, weight predecessor source = 0 := (Finset.mem_filter.mp hsource).2
  rw [linear_graph_path_coefficient_recurrence weight hacyclic]
  simp [hzero]

theorem linear_graph_path_value_evaluation : Statements.LinearGraphPathValueEvaluation (R := R) (V := V) := by
  classical
  intro weight hacyclic initial
  constructor
  · intro vertex hinput
    unfold linearGraphPathValue
    simp_rw [linear_graph_input_path_coefficient weight hacyclic vertex _ hinput, ite_mul, one_mul, zero_mul]
    simp [hinput]
  · intro vertex hnotinput
    unfold linearGraphPathValue
    calc
      (∑ source ∈ linearGraphInputs weight, linearGraphPathCoefficient weight source vertex * initial source) =
          ∑ source ∈ linearGraphInputs weight,
            (∑ predecessor : V, linearGraphPathCoefficient weight source predecessor * weight predecessor vertex) * initial source := by
        apply Finset.sum_congr rfl
        intro source hs
        have hne : source ≠ vertex := by
          intro he
          exact hnotinput (he ▸ hs)
        rw [linear_graph_path_coefficient_recurrence weight hacyclic, ite_eq_right (by simp [hne]), zero_add]
      _ = ∑ predecessor : V, weight predecessor vertex *
          ∑ source ∈ linearGraphInputs weight, linearGraphPathCoefficient weight source predecessor * initial source := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro predecessor hp
        apply Finset.sum_congr rfl
        intro source hs
        ring

theorem linear_graph_evaluation_unique : Statements.LinearGraphEvaluationUnique (R := R) (V := V) := by
  classical
  intro weight hacyclic initial first second hf hs
  funext vertex
  induction vertex using (linear_graph_predecessors_well_founded weight hacyclic).induction with
  | h vertex ih =>
    by_cases hinput : vertex ∈ linearGraphInputs weight
    · rw [hf.1 vertex hinput, hs.1 vertex hinput]
    · rw [hf.2 vertex hinput, hs.2 vertex hinput]
      apply Finset.sum_congr rfl
      intro predecessor hp
      by_cases hzero : weight predecessor vertex = 0
      · simp [hzero]
      · rw [ih predecessor hzero]

theorem linear_graph_evaluation_path_formula : Statements.LinearGraphEvaluationPathFormula (R := R) (V := V) := by
  intro weight hacyclic initial value hvalue vertex
  exact congrFun (linear_graph_evaluation_unique weight hacyclic initial value
    (linearGraphPathValue weight initial) hvalue (linear_graph_path_value_evaluation weight hacyclic initial)) vertex

theorem linear_graph_evaluation_matrix {ι : Type w} [Fintype ι] {ο : Type z} :
    Statements.LinearGraphEvaluationMatrix (R := R) (V := V) (ι := ι) (ο := ο) := by
  classical
  intro weight hacyclic input output initial value x hinitial heval o
  rw [linear_graph_evaluation_path_formula weight hacyclic initial value heval]
  unfold linearGraphPathValue
  rw [← Finset.sum_coe_sort]
  rw [← Equiv.sum_comp input]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hinitial]
  rfl

theorem linear_graph_transpose_evaluation : Statements.LinearGraphTransposeEvaluation (R := R) (V := V) := by
  intro weight hacyclic initial value heval vertex
  rw [linear_graph_evaluation_path_formula (Function.swap weight)
    ((linear_graph_transpose_acyclic weight).mpr hacyclic) initial value heval]
  unfold linearGraphPathValue
  rw [(linear_graph_transpose_endpoints weight).1]
  apply Finset.sum_congr rfl
  intro target ht
  rw [linear_graph_path_coefficient_transpose]

end MachineProofs.Arithmetic.Proofs
