module

public import specs.Arithmetic.LinearGraphPathAppend

/-!
# The last-edge recurrence for weighted path sums

Source: `sources/literature/KKB1986/paper.pdf`, Definition 2,
Definition 3 and Lemma 1, printed pp. 4–5. A path into a
vertex is either the singleton path at that vertex or a
prefix followed by one incoming edge. This disjoint
decomposition gives the coefficient recurrence needed to
identify the finite path sums with recursive vertex evaluation.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

/-- Definition 3's singleton path, with no edges and weight
one. Its given vertex supplies the nonempty-type certificate. -/
def linearGraphEmptyPath (vertex : V) : LinearGraphPathData V :=
  ⟨⟨0, Fintype.card_pos_iff.mpr ⟨vertex⟩⟩, fun _ => vertex⟩

/-- All choices of a prefix from `start` and a nonzero final
edge into `finish`. The first component is the joining vertex;
the second component is the entire prefix path, counted once. -/
noncomputable def linearGraphPathExtensions (weight : V → V → R)
    (start finish : V) : Finset (V × LinearGraphPathData V) := by
  classical
  exact Finset.univ.filter (fun candidate =>
    candidate.2 ∈ linearGraphPaths weight start candidate.1 ∧ weight candidate.1 finish ≠ 0)

namespace Statements

/-- A singleton path belongs to a specified endpoint path
set precisely when both endpoints equal its only vertex. -/
abbrev LinearGraphEmptyPathMembership : Prop := ∀ (weight : V → V → R)
  (vertex start finish : V), linearGraphEmptyPath vertex ∈ linearGraphPaths weight start finish ↔
    vertex = start ∧ vertex = finish

/-- No other zero-edge path starts at the specified vertex. -/
abbrev LinearGraphEmptyPathCharacterization : Prop := ∀ (path : LinearGraphPathData V)
  (start : V), path.1.val = 0 → path.2 0 = start → path = linearGraphEmptyPath start

/-- The zero-edge part of the path set is the one singleton
path when endpoints agree, and is empty otherwise. -/
abbrev LinearGraphZeroPathSet : Prop := by
  classical
  exact ∀ (weight : V → V → R) (start finish : V),
  (linearGraphPaths weight start finish).filter (fun path => path.1.val = 0) =
    if start = finish then {linearGraphEmptyPath start} else ∅

/-- Grouping all extensions by their joining vertex gives
the prefix coefficient multiplied by its final edge label. -/
abbrev LinearGraphExtensionSum : Prop := ∀ (weight : V → V → R) (start finish : V),
  (∑ candidate ∈ linearGraphPathExtensions weight start finish,
    linearPathWeight weight candidate.2.1.val candidate.2.2 * weight candidate.1 finish) =
  ∑ middle : V, linearGraphPathCoefficient weight start middle * weight middle finish

/-- In an acyclic graph, appending the final edge bijects
extensions with all positive-length paths, preserving weights. -/
abbrev LinearGraphPositivePathSum : Prop := ∀ weight : V → V → R,
  acyclicLinearWeights weight → ∀ start finish : V,
  (∑ path ∈ (linearGraphPaths weight start finish).filter (fun path => 0 < path.1.val),
    linearPathWeight weight path.1.val path.2) =
  ∑ middle : V, linearGraphPathCoefficient weight start middle * weight middle finish

/-- Lemma 1's coefficient recurrence: the empty path
contributes the Kronecker delta and every other path is
obtained by adding one incoming edge to its unique prefix. -/
abbrev LinearGraphPathCoefficientRecurrence : Prop := by
  classical
  exact ∀ weight : V → V → R,
  acyclicLinearWeights weight → ∀ start finish : V,
  linearGraphPathCoefficient weight start finish =
    (if start = finish then 1 else 0) +
      ∑ middle : V, linearGraphPathCoefficient weight start middle * weight middle finish

end Statements
end MachineProofs.Arithmetic
