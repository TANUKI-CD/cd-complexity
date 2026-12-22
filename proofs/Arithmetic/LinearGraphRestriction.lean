module

public import specs.Arithmetic.LinearGraphRestriction
public import proofs.Arithmetic.LinearGraphVertexCounts

/-! Proofs of the source pruning statements in
`specs/Arithmetic/LinearGraphRestriction.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

omit [Fintype V] in
theorem linear_graph_restriction_reachability : Statements.LinearGraphRestrictionReachability (R := R) (V := V) := by
  intro weight active hclosed predecessor vertex hreach
  induction hreach with
  | single hedge => exact fun hv => hclosed _ _ hv hedge
  | tail hreach hedge ih => exact fun hv => ih (hclosed _ _ hv hedge)

omit [Fintype V] in
theorem linear_graph_restriction_acyclic : Statements.LinearGraphRestrictionAcyclic (R := R) (V := V) := by
  intro weight active hacyclic vertex hreach
  apply hacyclic vertex.val
  have hmap : ∀ {a b : ↥active},
      Relation.TransGen (fun a b => linearGraphRestrictedWeights weight active a b ≠ 0) a b →
      Relation.TransGen (fun a b => weight a b ≠ 0) a.val b.val := by
    intro a b hr
    induction hr with
    | single hedge => exact Relation.TransGen.single hedge
    | tail hreach hedge ih => exact ih.tail hedge
  exact hmap hreach

theorem linear_graph_restriction_predecessor_count : Statements.LinearGraphRestrictionPredecessorCount (R := R) (V := V) := by
  classical
  intro weight active hclosed vertex
  apply Finset.card_bij (fun predecessor _ => predecessor.val)
  · intro predecessor hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  · intro predecessor hp other ho he
    exact Subtype.ext he
  · intro predecessor hp
    have hedge := (Finset.mem_filter.mp hp).2
    have hactive := hclosed predecessor vertex.val vertex.property hedge
    exact ⟨⟨predecessor, hactive⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedge⟩, rfl⟩

theorem linear_graph_restriction_input : Statements.LinearGraphRestrictionInput (R := R) (V := V) := by
  intro weight active hclosed vertex
  rw [← linear_graph_predecessors_empty, linear_graph_restriction_predecessor_count weight active hclosed,
    linear_graph_predecessors_empty]

theorem linear_graph_restriction_addition_count : Statements.LinearGraphRestrictionAdditionCount (R := R) (V := V) := by
  classical
  intro weight active hclosed
  rw [← linear_graph_vertex_addition_sum]
  congr 1
  simp only [linearGraphVertexAdditions, linear_graph_restriction_predecessor_count weight active hclosed]
  exact Finset.sum_coe_sort active (fun vertex => (linearGraphPredecessors weight vertex).card - 1)

theorem linear_graph_restriction_additions_le : Statements.LinearGraphRestrictionAdditionsLe (R := R) (V := V) := by
  classical
  intro weight active hclosed
  rw [linear_graph_restriction_addition_count weight active hclosed, ← linear_graph_vertex_addition_sum]
  apply Int.ofNat_le.mpr
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ active)

theorem linear_graph_restriction_scalar_products_le : Statements.LinearGraphRestrictionScalarProductsLe (R := R) (V := V) := by
  classical
  intro weight active
  unfold linearGraphScalarProducts
  apply Finset.card_le_card_of_injOn (fun edge : ↥active × ↥active => (edge.1.val, edge.2.val))
  · intro edge he
    obtain ⟨hedge, hscalar⟩ := Finset.mem_filter.mp he
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hedge).2⟩, hscalar⟩
  · intro edge he other ho heq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))

end MachineProofs.Arithmetic.Proofs
