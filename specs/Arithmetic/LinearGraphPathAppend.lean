module

public import specs.Arithmetic.LinearGraphPathSums
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Splitting a graph path at its final edge

Source: `sources/literature/KKB1986/paper.pdf`, Definition 3
and Lemma 1, printed pp. 4–5. The recursive evaluation at a
vertex sums over its incoming edges. The corresponding path
recursion removes the last vertex of each nonempty path, or
appends one outgoing edge to a prefix. These definitions and
identities retain the literal finite vertex arrays used in the
already specified weighted path sums.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

/-- Append the destination of one final edge. The bound
certificate ensures that the resulting array still fits the
exhaustive finite path representation of an acyclic graph. -/
def linearGraphPathAppend (path : LinearGraphPathData V) (finish : V)
    (hbound : path.1.val + 1 < Fintype.card V) : LinearGraphPathData V :=
  ⟨⟨path.1.val + 1, hbound⟩, Fin.snoc path.2 finish⟩

/-- Remove the last vertex from a nonempty-edge path. The
zero-edge case stays unchanged; prefix identities that remove
an edge explicitly require positive length. -/
def linearGraphPathPrefix : LinearGraphPathData V → LinearGraphPathData V
  | ⟨⟨0, hbound⟩, vertices⟩ => ⟨⟨0, hbound⟩, vertices⟩
  | ⟨⟨n + 1, hbound⟩, vertices⟩ =>
      ⟨⟨n, Nat.lt_trans (Nat.lt_succ_self n) hbound⟩, Fin.init vertices⟩

namespace Statements

/-- Appending a vertex gives a valid path exactly when its
prefix is valid and its final consecutive edge is present. -/
abbrev LinearPathAppendValidity : Prop := ∀ (weight : V → V → R) (n : ℕ)
  (vertices : Fin (n + 1) → V) (finish : V),
    linearPathValid weight (n + 1) (Fin.snoc vertices finish) ↔
      linearPathValid weight n vertices ∧ weight (vertices (Fin.last n)) finish ≠ 0

/-- The last edge contributes its one coefficient to the
source product of path weights. -/
abbrev LinearPathAppendWeight : Prop := ∀ (weight : V → V → R) (n : ℕ)
  (vertices : Fin (n + 1) → V) (finish : V),
    linearPathWeight weight (n + 1) (Fin.snoc vertices finish) =
      linearPathWeight weight n vertices * weight (vertices (Fin.last n)) finish

/-- A valid outgoing extension in an acyclic graph satisfies
the finite path bound, with no exceptional maximal-length case. -/
abbrev LinearGraphPathAppendBound : Prop := ∀ weight : V → V → R,
  acyclicLinearWeights weight → ∀ (path : LinearGraphPathData V) (finish : V),
    linearPathValid weight path.1.val path.2 →
    weight (path.2 (Fin.last path.1.val)) finish ≠ 0 → path.1.val + 1 < Fintype.card V

/-- A nonzero final edge extends a member of the source
path set to the specified new destination. -/
abbrev LinearGraphPathAppendMembership : Prop := ∀ (weight : V → V → R)
  (start middle finish : V) (path : LinearGraphPathData V)
  (hbound : path.1.val + 1 < Fintype.card V),
    path ∈ linearGraphPaths weight start middle → weight middle finish ≠ 0 →
      linearGraphPathAppend path finish hbound ∈ linearGraphPaths weight start finish

/-- Removing a nonempty path's last edge yields its valid
prefix and the nonzero final edge into the original destination. -/
abbrev LinearGraphPathPrefixMembership : Prop := ∀ (weight : V → V → R)
  (start finish : V) (path : LinearGraphPathData V), 0 < path.1.val →
    path ∈ linearGraphPaths weight start finish →
      linearGraphPathPrefix path ∈ linearGraphPaths weight start
        ((linearGraphPathPrefix path).2 (Fin.last (linearGraphPathPrefix path).1.val)) ∧
      weight ((linearGraphPathPrefix path).2 (Fin.last (linearGraphPathPrefix path).1.val)) finish ≠ 0

/-- Prefix extraction inverts every valid bounded append. -/
abbrev LinearGraphPathPrefixAppend : Prop := ∀ (path : LinearGraphPathData V) (finish : V)
  (hbound : path.1.val + 1 < Fintype.card V),
    linearGraphPathPrefix (linearGraphPathAppend path finish hbound) = path

/-- A positive path is recovered by appending its original
last vertex to its prefix, independently of the bound proof. -/
abbrev LinearGraphPathAppendPrefix : Prop := ∀ path : LinearGraphPathData V, 0 < path.1.val →
  ∀ hbound : (linearGraphPathPrefix path).1.val + 1 < Fintype.card V,
    linearGraphPathAppend (linearGraphPathPrefix path) (path.2 (Fin.last path.1.val)) hbound = path

/-- A positive path has exactly one more edge than its prefix. -/
abbrev LinearGraphPathPrefixLength : Prop := ∀ path : LinearGraphPathData V, 0 < path.1.val →
  (linearGraphPathPrefix path).1.val + 1 = path.1.val

end Statements
end MachineProofs.Arithmetic
