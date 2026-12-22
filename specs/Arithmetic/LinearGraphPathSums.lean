module

public import specs.Arithmetic.LinearGraphPaths
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi

/-!
# Finite weighted path sums and matrix transposition

Source: `sources/literature/KKB1986/paper.pdf`, Definition 3,
Lemma 2 and Theorem 1, printed pp. 4–6. In an acyclic graph
on `|V|` vertices, the preceding path-length bound shows that
every path is represented among arrays with fewer than `|V|`
edges. The finite path sums below implement Lemma 2's matrix
coefficient formula. Reversal gives its transpose identity.

This is the path-sum representation of the matrix. Its link
to Definition 2's recursively evaluated vertex forms is a
separate semantic obligation, rather than an assumed theorem.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

/-- All possible finite path arrays within the source DAG
length bound, before checking their edges and endpoints. -/
abbrev LinearGraphPathData (V : Type v) [Fintype V] :=
  Σ length : Fin (Fintype.card V), Fin (length.val + 1) → V

/-- The length-preserving involution reversing these arrays. -/
def linearGraphPathReverse (path : LinearGraphPathData V) : LinearGraphPathData V :=
  ⟨path.1, linearPathReverse path.1.val path.2⟩

/-- The source finite path set `P_A(start,finish)`, represented
by all valid bounded arrays with those two endpoints. -/
noncomputable def linearGraphPaths (weight : V → V → R) (start finish : V) : Finset (LinearGraphPathData V) := by
  classical
  exact Finset.univ.filter (fun path => linearPathValid weight path.1.val path.2 ∧
    path.2 0 = start ∧ path.2 (Fin.last path.1.val) = finish)

/-- Lemma 2's coefficient: sum the literal products of edge
labels over all paths between the specified vertices. -/
noncomputable def linearGraphPathCoefficient (weight : V → V → R) (start finish : V) : R :=
  ∑ path ∈ linearGraphPaths weight start finish, linearPathWeight weight path.1.val path.2

/-- Lemma 2's matrix representation, with output indices
as rows and input indices as columns. The source uses
bijections onto inputs and outputs; the transpose identity
below also holds for arbitrary fixed vertex selections.
The printed Lemma 2 writes `β(i),γ(j)` beside `M_A(i,j)`;
the indices here follow Definition 4's `M_A x = F_A`, so
entry `(o,i)` uses the path from input `i` to output `o`. -/
noncomputable def linearGraphPathMatrix {ι : Type w} {ο : Type z}
    (weight : V → V → R) (input : ι → V) (output : ο → V) : ο → ι → R :=
  fun o i => linearGraphPathCoefficient weight (input i) (output o)

namespace Statements

/-- Array reversal remains an involution after the finite
path-length data are bundled with the vertices. -/
abbrev LinearGraphPathReverseInvolution : Prop := ∀ path : LinearGraphPathData V,
  linearGraphPathReverse (linearGraphPathReverse path) = path

/-- The literal finite source path sets correspond bijectively
under reversal, with graph direction and endpoints exchanged. -/
abbrev LinearGraphPathReverseMembership : Prop := ∀ (weight : V → V → R) (start finish : V)
  (path : LinearGraphPathData V),
    linearGraphPathReverse path ∈ linearGraphPaths (Function.swap weight) finish start ↔
      path ∈ linearGraphPaths weight start finish

/-- The source reversed path sum equals the original
coefficient because both the finite path set and each
commutative product of weights are preserved. -/
abbrev LinearGraphPathCoefficientTranspose : Prop := ∀ (weight : V → V → R) (start finish : V),
  linearGraphPathCoefficient (Function.swap weight) finish start = linearGraphPathCoefficient weight start finish

/-- The path-sum matrices satisfy the ordinary transpose
identity used in the proof of the source Theorem 1. -/
abbrev LinearGraphPathMatrixTranspose {ι : Type w} {ο : Type z} : Prop :=
  ∀ (weight : V → V → R) (input : ι → V) (output : ο → V),
    linearGraphPathMatrix (Function.swap weight) output input = Function.swap (linearGraphPathMatrix weight input output)

end Statements
end MachineProofs.Arithmetic
