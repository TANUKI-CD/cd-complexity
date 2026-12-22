module

public import specs.Arithmetic.LinearGraphOutputPruning
public import proofs.Arithmetic.LinearGraphRestrictionEvaluation

/-! Proofs of the source output-normalization pruning in
`specs/Arithmetic/LinearGraphOutputPruning.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

theorem linear_graph_coefficient_reachability : Statements.LinearGraphCoefficientReachability (R := R) (V := V) := by
  classical
  intro weight start finish hcoefficient
  have hnonempty : (linearGraphPaths weight start finish).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    exact hcoefficient (by rw [linearGraphPathCoefficient, he, Finset.sum_empty])
  obtain ⟨path, hp⟩ := hnonempty
  have hpath := (Finset.mem_filter.mp hp).2
  by_cases hzero : path.1.val = 0
  · have hempty := linear_graph_empty_path_characterization path start hzero hpath.2.1
    subst path
    have hfinish : start = finish := hpath.2.2
    rw [← hfinish]
  · have hpositive : 0 < path.1.val := Nat.pos_of_ne_zero hzero
    have hlt : (0 : Fin (path.1.val + 1)) < Fin.last path.1.val := by
      change 0 < path.1.val
      exact hpositive
    have hreach := linear_path_reachability weight path.1.val path.2 hpath.1 0 (Fin.last path.1.val) hlt
    rw [hpath.2.1, hpath.2.2] at hreach
    exact hreach.to_reflTransGen

theorem linear_graph_output_ancestors_contain_targets : Statements.LinearGraphOutputAncestorsContainTargets (R := R) (V := V) := by
  classical
  intro weight targets target ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, target, ht, Relation.ReflTransGen.refl⟩

theorem linear_graph_output_ancestors_closed : Statements.LinearGraphOutputAncestorsClosed (R := R) (V := V) := by
  classical
  intro weight targets predecessor vertex hv hedge
  obtain ⟨target, ht, hreach⟩ := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, target, ht, hreach.head hedge⟩

theorem linear_graph_pruned_output_membership : Statements.LinearGraphPrunedOutputMembership (R := R) (V := V) := by
  classical
  intro weight targets htargets vertex
  constructor
  · intro houtput
    obtain ⟨target, ht, hreach⟩ := (Finset.mem_filter.mp vertex.property).2
    rcases hreach.cases_head with he | ⟨successor, hedge, hrest⟩
    · exact he.symm ▸ ht
    · have hs : successor ∈ linearGraphOutputAncestors weight targets :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, target, ht, hrest⟩
      have hzero := (Finset.mem_filter.mp houtput).2 ⟨successor, hs⟩
      exact (hedge hzero).elim
  · intro ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro successor
    exact (Finset.mem_filter.mp (htargets ht)).2 successor.val

theorem linear_graph_nonzero_coefficient_retained : Statements.LinearGraphNonzeroCoefficientRetained (R := R) (V := V) := by
  classical
  intro weight targets source hnonzero
  obtain ⟨target, ht, hcoefficient⟩ := hnonzero
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, target, ht,
    linear_graph_coefficient_reachability weight source target hcoefficient⟩

theorem linear_graph_prune_outputs {ι : Type w} {ο : Type z} [Fintype ο] :
    Statements.LinearGraphPruneOutputs (R := R) (V := V) (ι := ι) (ο := ο) := by
  classical
  intro weight hacyclic input output hinjective hleaves hused
  let targets : Finset V := linearGraphRequestedVertices output
  let active := linearGraphOutputAncestors weight targets
  let restricted := linearGraphRestrictedWeights weight active
  have hclosed : LinearGraphPredecessorClosed weight active := linear_graph_output_ancestors_closed weight targets
  have htargets : targets ⊆ linearGraphOutputs weight := by
    intro vertex hv
    obtain ⟨o, ho, he⟩ := Finset.mem_image.mp hv
    exact he ▸ hleaves o
  have hinputActive (i : ι) : (input i).val ∈ active := by
    obtain ⟨o, hcoefficient⟩ := hused i
    exact linear_graph_nonzero_coefficient_retained weight targets (input i).val
      ⟨output o, Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩, hcoefficient⟩
  have houtputActive (o : ο) : output o ∈ active :=
    linear_graph_output_ancestors_contain_targets weight targets (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)
  let inputMap : ι → {vertex // vertex ∈ linearGraphInputs restricted} := fun i =>
    ⟨⟨(input i).val, hinputActive i⟩,
      (linear_graph_restriction_input weight active hclosed _).mpr (input i).property⟩
  have hiInjective : Function.Injective inputMap := by
    intro i j he
    apply input.injective
    exact Subtype.ext (congrArg (fun vertex => vertex.val.val) he)
  have hiSurjective : Function.Surjective inputMap := by
    intro vertex
    have hsource := (linear_graph_restriction_input weight active hclosed vertex.val).mp vertex.property
    obtain ⟨i, hi⟩ := input.surjective ⟨vertex.val.val, hsource⟩
    refine ⟨i, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (input i).val = vertex.val.val
    exact congrArg Subtype.val hi
  let outputMap : ο → {vertex // vertex ∈ linearGraphOutputs restricted} := fun o =>
    ⟨⟨output o, houtputActive o⟩,
      (linear_graph_pruned_output_membership weight targets htargets _).mpr
        (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩)⟩
  have hoInjective : Function.Injective outputMap := by
    intro o p he
    exact hinjective (congrArg (fun vertex => vertex.val.val) he)
  have hoSurjective : Function.Surjective outputMap := by
    intro vertex
    have ht := (linear_graph_pruned_output_membership weight targets htargets vertex.val).mp vertex.property
    obtain ⟨o, ho, he⟩ := Finset.mem_image.mp ht
    exact ⟨o, Subtype.ext (Subtype.ext he)⟩
  let input' := Equiv.ofBijective inputMap ⟨hiInjective, hiSurjective⟩
  let output' := Equiv.ofBijective outputMap ⟨hoInjective, hoSurjective⟩
  refine ⟨input', output', linear_graph_restriction_acyclic weight active hacyclic,
    (fun _ => rfl), (fun _ => rfl), ?_,
    linear_graph_restriction_additions_le weight active hclosed,
    linear_graph_restriction_scalar_products_le weight active⟩
  exact linear_graph_restriction_matrix weight active hacyclic hclosed
    (fun i => (input i).val) output (fun i => (input i).property) hinputActive houtputActive

end MachineProofs.Arithmetic.Proofs
