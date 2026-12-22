module

public import specs.Arithmetic.LinearGraphCounts
public import Mathlib.Data.Fin.Rev
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted path reversal in the transposition argument

Source: `sources/literature/KKB1986/paper.pdf`, Definition 3
and the proof of Theorem 1, printed pp. 4–6. A path with
`n` edges is an array of `n+1` vertices. Its validity checks
each consecutive edge in the nonzero support, and its weight
is the product of their labels. A zero-edge path has weight
one. Reversing the array while reversing the graph preserves
validity and weight over the source commutative coefficient
ring; endpoints exchange. These facts supply the path
bijection used for transposing the associated matrix.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v
variable {R : Type u} [CommRing R] {V : Type v}

/-- Definition 3's consecutive-edge condition on a finite
vertex sequence with `n` edges. -/
def linearPathValid (weight : V → V → R) (n : ℕ) (vertices : Fin (n + 1) → V) : Prop :=
  ∀ i : Fin n, weight (vertices i.castSucc) (vertices i.succ) ≠ 0

/-- Definition 3's product of path-edge weights. The empty
edge product at `n=0` is exactly the source value one. -/
def linearPathWeight (weight : V → V → R) (n : ℕ) (vertices : Fin (n + 1) → V) : R :=
  ∏ i : Fin n, weight (vertices i.castSucc) (vertices i.succ)

/-- The source reversed path `Pᵀ`, retaining its length. -/
def linearPathReverse (n : ℕ) (vertices : Fin (n + 1) → V) : Fin (n + 1) → V :=
  fun i => vertices i.rev

namespace Statements

/-- A singleton-vertex path contributes the unit coefficient. -/
abbrev LinearPathWeightZero : Prop := ∀ (weight : V → V → R) (vertices : Fin 1 → V),
  linearPathWeight weight 0 vertices = 1

/-- Reversal is an involution on the literal vertex arrays. -/
abbrev LinearPathReverseInvolution : Prop := ∀ (n : ℕ) (vertices : Fin (n + 1) → V),
  linearPathReverse n (linearPathReverse n vertices) = vertices

/-- The source path bijection exchanges its two endpoints. -/
abbrev LinearPathReverseEndpoints : Prop := ∀ (n : ℕ) (vertices : Fin (n + 1) → V),
  linearPathReverse n vertices 0 = vertices (Fin.last n) ∧
  linearPathReverse n vertices (Fin.last n) = vertices 0

/-- A reversed sequence is a path in the reversed graph
exactly when the original is a path in the original graph. -/
abbrev LinearPathReverseValidity : Prop := ∀ (weight : V → V → R) (n : ℕ) (vertices : Fin (n + 1) → V),
  linearPathValid (Function.swap weight) n (linearPathReverse n vertices) ↔ linearPathValid weight n vertices

/-- Every reversed path retains its product weight, the
commutative-ring identity used in the source Theorem 1. -/
abbrev LinearPathReverseWeight : Prop := ∀ (weight : V → V → R) (n : ℕ) (vertices : Fin (n + 1) → V),
  linearPathWeight (Function.swap weight) n (linearPathReverse n vertices) = linearPathWeight weight n vertices

/-- Every forward portion of a valid path witnesses a
nonempty directed walk between the corresponding vertices. -/
abbrev LinearPathReachability : Prop := ∀ (weight : V → V → R) (n : ℕ) (vertices : Fin (n + 1) → V),
  linearPathValid weight n vertices → ∀ i j : Fin (n + 1), i < j →
    Relation.TransGen (fun u v => weight u v ≠ 0) (vertices i) (vertices j)

/-- Acyclicity makes every source path vertex-distinct;
a repeated vertex would give a nonempty directed cycle. -/
abbrev LinearPathInjective : Prop := ∀ (weight : V → V → R), acyclicLinearWeights weight →
  ∀ (n : ℕ) (vertices : Fin (n + 1) → V), linearPathValid weight n vertices → Function.Injective vertices

/-- In a finite acyclic algorithm, a path has at most `|V|`
vertices. This supplies a finite bound for the source path sums. -/
abbrev LinearPathLengthBound [Fintype V] : Prop := ∀ (weight : V → V → R), acyclicLinearWeights weight →
  ∀ (n : ℕ) (vertices : Fin (n + 1) → V), linearPathValid weight n vertices → n + 1 ≤ Fintype.card V

end Statements
end MachineProofs.Arithmetic
