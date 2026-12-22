module

public import specs.Arithmetic.LinearGraphRestrictionEvaluation
public import proofs.Arithmetic.LinearGraphRestriction

/-! Proofs of the source pruning semantics in
`specs/Arithmetic/LinearGraphRestrictionEvaluation.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

theorem linear_graph_restriction_weighted_sum : Statements.LinearGraphRestrictionWeightedSum (R := R) (V := V) := by
  classical
  intro weight active hclosed value vertex
  change (∑ predecessor : ↥active, weight predecessor.val vertex.val * value predecessor.val) = _
  rw [Finset.sum_coe_sort active (fun predecessor => weight predecessor vertex.val * value predecessor)]
  apply Finset.sum_subset (Finset.subset_univ active)
  intro predecessor hp hnotactive
  have hzero : weight predecessor vertex.val = 0 := by
    by_contra hnonzero
    exact hnotactive (hclosed predecessor vertex.val vertex.property hnonzero)
  rw [hzero, zero_mul]

theorem linear_graph_restriction_evaluation : Statements.LinearGraphRestrictionEvaluation (R := R) (V := V) := by
  intro weight active hclosed initial value heval
  constructor
  · intro vertex hsource
    exact heval.1 vertex.val ((linear_graph_restriction_input weight active hclosed vertex).mp hsource)
  · intro vertex hnotsource
    have horiginal : vertex.val ∉ linearGraphInputs weight :=
      fun hs => hnotsource ((linear_graph_restriction_input weight active hclosed vertex).mpr hs)
    rw [linear_graph_restriction_weighted_sum weight active hclosed]
    exact heval.2 vertex.val horiginal

theorem linear_graph_restriction_path_value : Statements.LinearGraphRestrictionPathValue (R := R) (V := V) := by
  intro weight active hacyclic hclosed initial vertex
  have hrestricted := linear_graph_restriction_evaluation weight active hclosed initial
    (linearGraphPathValue weight initial) (linear_graph_path_value_evaluation weight hacyclic initial)
  have hac := linear_graph_restriction_acyclic weight active hacyclic
  have he := linear_graph_evaluation_unique (linearGraphRestrictedWeights weight active) hac
    (fun vertex => initial vertex.val)
    (linearGraphPathValue (linearGraphRestrictedWeights weight active) (fun vertex => initial vertex.val))
    (fun vertex => linearGraphPathValue weight initial vertex.val)
    (linear_graph_path_value_evaluation (linearGraphRestrictedWeights weight active) hac _) hrestricted
  exact congrFun he vertex

theorem linear_graph_restriction_source_coefficient : Statements.LinearGraphRestrictionSourceCoefficient (R := R) (V := V) := by
  classical
  intro weight active hacyclic hclosed source vertex hsource
  have hrestrictedSource := (linear_graph_restriction_input weight active hclosed source).mpr hsource
  have he := linear_graph_restriction_path_value weight active hacyclic hclosed
    (fun predecessor => if predecessor = source.val then (1 : R) else 0) vertex
  have hequal (predecessor : ↥active) : predecessor.val = source.val ↔ predecessor = source :=
    Subtype.ext_iff.symm
  simpa [linearGraphPathValue, mul_ite, hequal, hsource, hrestrictedSource] using he

theorem linear_graph_restriction_matrix {ι : Type w} {ο : Type z} :
    Statements.LinearGraphRestrictionMatrix (R := R) (V := V) (ι := ι) (ο := ο) := by
  intro weight active hacyclic hclosed input output hsource hinput houtput
  funext o i
  exact linear_graph_restriction_source_coefficient weight active hacyclic hclosed
    ⟨input i, hinput i⟩ ⟨output o, houtput o⟩ (hsource i)

end MachineProofs.Arithmetic.Proofs
