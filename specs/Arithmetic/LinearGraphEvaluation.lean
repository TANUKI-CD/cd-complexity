module

public import specs.Arithmetic.LinearGraphPathRecurrence
public import Mathlib.Data.Fintype.BigOperators

/-!
# Recursive evaluation and the associated matrix

Source: `sources/literature/KKB1986/paper.pdf`, Definition 2,
Lemmas 1–2 and Theorem 1, printed pp. 4–6. Source vertices
carry their assigned inputs; every other vertex sums its
weighted predecessor values. The literal finite path sums
satisfy these equations uniquely. Consequently their matrix
is the matrix of the recursively evaluated algorithm, and
edge reversal computes its transpose.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z
variable {R : Type u} [CommRing R] {V : Type v} [ambientFintypeV : Fintype V]

/-- Definition 2's evaluation equations. `initial` is read
only at source vertices. Every other vertex is the weighted
sum of its predecessors; zero weights omit absent edges. -/
def LinearGraphEvaluation (weight : V → V → R) (initial value : V → R) : Prop :=
  (∀ vertex, vertex ∈ linearGraphInputs weight → value vertex = initial vertex) ∧
  (∀ vertex, vertex ∉ linearGraphInputs weight →
    value vertex = ∑ predecessor : V, weight predecessor vertex * value predecessor)

/-- Lemma 1's proposed value at every vertex: the sum of
source inputs times the corresponding sums of path weights. -/
noncomputable def linearGraphPathValue (weight : V → V → R) (initial : V → R) (vertex : V) : R :=
  ∑ source ∈ linearGraphInputs weight, linearGraphPathCoefficient weight source vertex * initial source

namespace Statements

variable (ambientFintypeV) in
/-- Finite acyclicity permits induction over predecessors.
This justifies the uniqueness of Definition 2's recursion. -/
abbrev LinearGraphPredecessorsWellFounded [Fintype V] : Prop := ∀ weight : V → V → R,
  acyclicLinearWeights weight → WellFounded (fun predecessor vertex => weight predecessor vertex ≠ 0)

/-- No path enters a source along an edge, so its path
coefficient is the singleton-path Kronecker delta. -/
abbrev LinearGraphInputPathCoefficient : Prop := by
  classical
  exact ∀ weight : V → V → R, acyclicLinearWeights weight → ∀ (source start : V),
    source ∈ linearGraphInputs weight → linearGraphPathCoefficient weight start source =
      if start = source then 1 else 0

/-- The finite path formula satisfies both clauses of the
source Definition 2, including isolated source vertices. -/
abbrev LinearGraphPathValueEvaluation : Prop := ∀ weight : V → V → R,
  acyclicLinearWeights weight → ∀ initial : V → R,
    LinearGraphEvaluation weight initial (linearGraphPathValue weight initial)

/-- The source recursive evaluation has only one solution. -/
abbrev LinearGraphEvaluationUnique : Prop := ∀ weight : V → V → R,
  acyclicLinearWeights weight → ∀ initial first second : V → R,
    LinearGraphEvaluation weight initial first → LinearGraphEvaluation weight initial second → first = second

/-- Lemma 1: every actual recursively evaluated vertex has
the specified source-input and weighted-path expansion. -/
abbrev LinearGraphEvaluationPathFormula : Prop := ∀ weight : V → V → R,
  acyclicLinearWeights weight → ∀ initial value : V → R,
    LinearGraphEvaluation weight initial value → ∀ vertex,
      value vertex = linearGraphPathValue weight initial vertex

/-- Lemma 2: enumerate the actual source vertices by a
bijection, then every selected output equals the product of
the path matrix with the independent source input vector. -/
abbrev LinearGraphEvaluationMatrix {ι : Type w} [Fintype ι] {ο : Type z} : Prop :=
  ∀ weight : V → V → R, acyclicLinearWeights weight →
  ∀ (input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight}) (output : ο → V)
    (initial value : V → R) (x : ι → R),
    (∀ i, initial (input i).val = x i) → LinearGraphEvaluation weight initial value →
    ∀ o, value (output o) =
      ∑ i : ι, linearGraphPathMatrix weight (fun i => (input i).val) output o i * x i

/-- Theorem 1 in vertex coordinates: actual evaluation of
the reversed algorithm uses the original output vertices as
inputs and the original matrix coefficients with exchanged
endpoints. Together with the preceding matrix theorem this
is the ordinary matrix transpose of the computed algorithm. -/
abbrev LinearGraphTransposeEvaluation : Prop := ∀ weight : V → V → R,
  acyclicLinearWeights weight → ∀ initial value : V → R,
    LinearGraphEvaluation (Function.swap weight) initial value → ∀ vertex,
      value vertex = ∑ target ∈ linearGraphOutputs weight,
        linearGraphPathCoefficient weight vertex target * initial target

end Statements
end MachineProofs.Arithmetic
