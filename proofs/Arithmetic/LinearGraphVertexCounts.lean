module

public import specs.Arithmetic.LinearGraphVertexCounts
public import proofs.Arithmetic.LinearGraphEvaluation

/-! Proofs of the graph vertex counts and evaluation levels
in `specs/Arithmetic/LinearGraphVertexCounts.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

theorem linear_graph_predecessors_empty : Statements.LinearGraphPredecessorsEmpty (R := R) (V := V) := by
  classical
  intro weight vertex
  simp [linearGraphPredecessors, linearGraphInputs, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]

theorem linear_graph_indegree_sum : Statements.LinearGraphIndegreeSum (R := R) (V := V) := by
  classical
  intro weight
  simp only [linearGraphEdges, linearGraphPredecessors, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem linear_graph_vertex_addition_sum : Statements.LinearGraphVertexAdditionSum (R := R) (V := V) := by
  classical
  intro weight
  have hlocal (vertex : V) : (linearGraphVertexAdditions weight vertex : ℤ) =
      ((linearGraphPredecessors weight vertex).card : ℤ) - 1 +
        if vertex ∈ linearGraphInputs weight then 1 else 0 := by
    unfold linearGraphVertexAdditions
    by_cases hinput : vertex ∈ linearGraphInputs weight
    · have hzero := (linear_graph_predecessors_empty weight vertex).mpr hinput
      simp [hzero, hinput]
    · have hnonzero : (linearGraphPredecessors weight vertex).card ≠ 0 :=
        fun he => hinput ((linear_graph_predecessors_empty weight vertex).mp he)
      rw [Nat.cast_sub (by omega : 1 ≤ (linearGraphPredecessors weight vertex).card)]
      simp [hinput]
  have hinputs : (∑ vertex : V, if vertex ∈ linearGraphInputs weight then (1 : ℤ) else 0) =
      ((linearGraphInputs weight).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  rw [Nat.cast_sum]
  simp_rw [hlocal]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hinputs, ← Nat.cast_sum,
    ← linear_graph_indegree_sum]
  simp [linearGraphAdditions]

theorem linear_graph_level_strict : Statements.LinearGraphLevelStrict (R := R) (V := V) := by
  classical
  intro weight hacyclic predecessor vertex hedge
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro earlier he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp he).2).trans (Relation.TransGen.single hedge)⟩
  · intro he
    have hp : predecessor ∈ linearGraphAncestors weight vertex :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single hedge⟩
    rw [← he] at hp
    exact hacyclic predecessor (Finset.mem_filter.mp hp).2

theorem linear_graph_level_bound : Statements.LinearGraphLevelBound (R := R) (V := V) := by
  classical
  intro weight hacyclic vertex
  change (linearGraphAncestors weight vertex).card < Fintype.card V
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_univ _, ?_⟩
  intro he
  have hv : vertex ∈ linearGraphAncestors weight vertex := he.symm ▸ Finset.mem_univ vertex
  exact hacyclic vertex (Finset.mem_filter.mp hv).2

theorem linear_graph_stage_successor : Statements.LinearGraphStageSuccessor (R := R) (V := V) := by
  classical
  intro weight k
  constructor
  · ext vertex
    simp only [linearGraphStage, linearGraphLayer, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union]
    omega
  · apply Finset.disjoint_left.mpr
    intro vertex hs hl
    have hlt := (Finset.mem_filter.mp hs).2
    have heq := (Finset.mem_filter.mp hl).2
    omega

theorem linear_graph_stage_exhaustive : Statements.LinearGraphStageExhaustive (R := R) (V := V) := by
  classical
  intro weight hacyclic
  apply Finset.eq_univ_iff_forall.mpr
  intro vertex
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, linear_graph_level_bound weight hacyclic vertex⟩

end MachineProofs.Arithmetic.Proofs
