module

public import specs.Arithmetic.LinearGraphVertexCounts

/-!
# Pruning a predecessor-closed part of a linear algorithm

Source: `sources/literature/KKB1986/paper.pdf`, Note 1 after
Definition 6, printed p. 6. Removing vertices unused by the
requested outputs must retain every predecessor of a retained
vertex. Such restriction preserves the retained predecessor
sums, their source status, and acyclicity. Its addition count
is the sum of the original local costs at retained vertices;
both addition and fixed-scalar counts therefore cannot increase.
This is the pruning component of the source normalization claim.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

/-- Every operand of a retained vertex is retained. This
is the precise closure required when pruning a linear algorithm. -/
def LinearGraphPredecessorClosed (weight : V → V → R) (active : Finset V) : Prop :=
  ∀ predecessor vertex, vertex ∈ active → weight predecessor vertex ≠ 0 → predecessor ∈ active

/-- The induced weighted graph on the retained vertices;
every retained edge keeps its original nonzero coefficient. -/
def linearGraphRestrictedWeights (weight : V → V → R) (active : Finset V) :
    ↥active → ↥active → R := fun predecessor vertex => weight predecessor.val vertex.val

namespace Statements

/-- Predecessor closure extends along every nonempty path
into a retained vertex. -/
abbrev LinearGraphRestrictionReachability : Prop := ∀ (weight : V → V → R) (active : Finset V),
  LinearGraphPredecessorClosed weight active → ∀ predecessor vertex,
    Relation.TransGen (fun a b => weight a b ≠ 0) predecessor vertex →
    vertex ∈ active → predecessor ∈ active

/-- Restriction of an acyclic algorithm is still acyclic. -/
abbrev LinearGraphRestrictionAcyclic : Prop := ∀ (weight : V → V → R) (active : Finset V),
  acyclicLinearWeights weight → acyclicLinearWeights (linearGraphRestrictedWeights weight active)

/-- A retained vertex keeps every incoming edge, so its
restricted and original indegrees are identical. -/
abbrev LinearGraphRestrictionPredecessorCount : Prop := ∀ (weight : V → V → R) (active : Finset V),
  LinearGraphPredecessorClosed weight active → ∀ vertex : ↥active,
    (linearGraphPredecessors (linearGraphRestrictedWeights weight active) vertex).card =
      (linearGraphPredecessors weight vertex.val).card

/-- A retained vertex is an input exactly when it was
an input before pruning; no new input variables are created. -/
abbrev LinearGraphRestrictionInput : Prop := ∀ (weight : V → V → R) (active : Finset V),
  LinearGraphPredecessorClosed weight active → ∀ vertex : ↥active,
    vertex ∈ linearGraphInputs (linearGraphRestrictedWeights weight active) ↔
      vertex.val ∈ linearGraphInputs weight

/-- The restricted addition count is precisely the sum of
the original indegree-minus-one costs at retained vertices. -/
abbrev LinearGraphRestrictionAdditionCount : Prop := ∀ (weight : V → V → R) (active : Finset V),
  LinearGraphPredecessorClosed weight active →
    linearGraphAdditions (linearGraphRestrictedWeights weight active) =
      ((∑ vertex ∈ active, linearGraphVertexAdditions weight vertex : ℕ) : ℤ)

/-- The addition-count assertion in Note 1 for pruning:
discarded vertices have nonnegative local costs. -/
abbrev LinearGraphRestrictionAdditionsLe : Prop := ∀ (weight : V → V → R) (active : Finset V),
  LinearGraphPredecessorClosed weight active →
    linearGraphAdditions (linearGraphRestrictedWeights weight active) ≤ linearGraphAdditions weight

/-- The same pruning cannot increase Note 1's fixed-scalar
count: retained labelled edges inject into the original ones. -/
abbrev LinearGraphRestrictionScalarProductsLe : Prop := ∀ (weight : V → V → R) (active : Finset V),
  linearGraphScalarProducts (linearGraphRestrictedWeights weight active) ≤ linearGraphScalarProducts weight

end Statements
end MachineProofs.Arithmetic
