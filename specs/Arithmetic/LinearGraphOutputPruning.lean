module

public import specs.Arithmetic.LinearGraphRestrictionEvaluation

/-!
# Keeping exactly the requested output vertices

Source: `sources/literature/KKB1986/paper.pdf`, Note 1
following Definition 6 and the no-zero-column condition in
Theorem 2, printed pp. 6–7. Keep precisely the requested
outputs and all their ancestors. If the requested vertices
are original leaves, they become exactly the restricted
algorithm's outputs. A nonzero matrix column ensures its
source input is retained. Pruning then preserves the matrix
while decreasing neither input coverage nor requested outputs,
and never increases either arithmetic count.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

/-- The finite set of requested vertex occurrences after
forgetting repetitions. Keeping this construction named fixes
one finite-set representation for all subsequent restrictions. -/
noncomputable def linearGraphRequestedVertices {ο : Type w} [Fintype ο] (output : ο → V) : Finset V := by
  classical
  exact Finset.univ.image output

/-- Requested output vertices and all vertices having a
directed path to them; reflexive paths retain the outputs too. -/
noncomputable def linearGraphOutputAncestors (weight : V → V → R) (targets : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun vertex => ∃ target ∈ targets,
    Relation.ReflTransGen (fun predecessor vertex => weight predecessor vertex ≠ 0) vertex target)

namespace Statements

/-- A nonzero path coefficient witnesses reachability,
including the singleton path when the two vertices agree. -/
abbrev LinearGraphCoefficientReachability : Prop := ∀ (weight : V → V → R) (start finish : V),
  linearGraphPathCoefficient weight start finish ≠ 0 →
    Relation.ReflTransGen (fun predecessor vertex => weight predecessor vertex ≠ 0) start finish

/-- Every requested output survives ancestor pruning. -/
abbrev LinearGraphOutputAncestorsContainTargets : Prop := ∀ (weight : V → V → R) (targets : Finset V),
  targets ⊆ linearGraphOutputAncestors weight targets

/-- The ancestor set retains every incoming operand. -/
abbrev LinearGraphOutputAncestorsClosed : Prop := ∀ (weight : V → V → R) (targets : Finset V),
  LinearGraphPredecessorClosed weight (linearGraphOutputAncestors weight targets)

/-- If the requested vertices are original output leaves,
they are exactly the leaves of the pruned graph. -/
abbrev LinearGraphPrunedOutputMembership : Prop := ∀ (weight : V → V → R) (targets : Finset V),
  targets ⊆ linearGraphOutputs weight → ∀ vertex : ↥(linearGraphOutputAncestors weight targets),
    vertex ∈ linearGraphOutputs (linearGraphRestrictedWeights weight (linearGraphOutputAncestors weight targets)) ↔
      vertex.val ∈ targets

/-- A source with a nonzero coefficient at a demanded
output survives. This verifies the source Theorem 2's use of
the no-zero-column hypothesis in the pruning step. -/
abbrev LinearGraphNonzeroCoefficientRetained : Prop := ∀ (weight : V → V → R) (targets : Finset V) (source : V),
  (∃ target ∈ targets, linearGraphPathCoefficient weight source target ≠ 0) →
    source ∈ linearGraphOutputAncestors weight targets

/-- Note 1's pruning, with explicit input and output
indexings: distinct selected leaves give exactly the requested
output vector. Nonzero selected columns retain every original
input. The selected matrix is unchanged and both arithmetic
counts cannot increase. Attaching copies of repeated or
interior requested forms is a separate normalization step. -/
abbrev LinearGraphPruneOutputs {ι : Type w} {ο : Type z} [Fintype ο] : Prop := by
  classical
  exact ∀ weight : V → V → R, acyclicLinearWeights weight →
  ∀ (input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight}) (output : ο → V),
    Function.Injective output → (∀ o, output o ∈ linearGraphOutputs weight) →
    (∀ i, ∃ o, linearGraphPathCoefficient weight (input i).val (output o) ≠ 0) →
    let active := linearGraphOutputAncestors weight (linearGraphRequestedVertices output)
    let restricted := linearGraphRestrictedWeights weight active
    ∃ (input' : ι ≃ {vertex // vertex ∈ linearGraphInputs restricted})
      (output' : ο ≃ {vertex // vertex ∈ linearGraphOutputs restricted}),
      acyclicLinearWeights restricted ∧
      (∀ i, (input' i).val.val = (input i).val) ∧ (∀ o, (output' o).val.val = output o) ∧
      linearGraphPathMatrix restricted (fun i => (input' i).val) (fun o => (output' o).val) =
        linearGraphPathMatrix weight (fun i => (input i).val) output ∧
      linearGraphAdditions restricted ≤ linearGraphAdditions weight ∧
      linearGraphScalarProducts restricted ≤ linearGraphScalarProducts weight

end Statements
end MachineProofs.Arithmetic
