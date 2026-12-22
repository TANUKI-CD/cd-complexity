module

public import specs.Arithmetic.LinearMatrixPrograms

/-!
# Actual matrix traces and transposed graph counts

Source: `sources/literature/KKB1986/paper.pdf`, Lemma 2,
Theorem 1, Definition 6 and Note 2, printed pp. 5–6.
Compile a graph into a matrix program, or reverse it first
and compile the transpose. Both are actual semantic traces,
with exactly the cited graph addition counts. These give
upper bounds on the minimum over all matrix traces.

The converse normalization of an arbitrary trace to a graph
with exactly the requested inputs and outputs is not assumed
here; it is needed to deduce the unrestricted minimum duality.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe v w z
variable {V : Type v} [Fintype V] {ι : Type w} [Fintype ι] {ο : Type z}

/-- The exact path matrix of an acyclic graph has a genuine
linear trace with its source graph addition count. Output
selection can be arbitrary; the inputs enumerate actual sources. -/
abbrev LinearGraphMatrixProgram : Prop := ∀ weight : V → V → ℝ,
  acyclicLinearWeights weight →
  ∀ (input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight}) (output : ο → V),
    ∃ count : ℕ,
      LinearMatrixProgram (linearGraphPathMatrix weight (fun i => (input i).val) output) count ∧
      (count : ℤ) = linearGraphAdditions weight

/-- In particular, a graph's exact arithmetic count bounds
the minimum among all traces computing its matrix. -/
abbrev LinearGraphMatrixMinimumBound : Prop := ∀ weight : V → V → ℝ,
  acyclicLinearWeights weight →
  ∀ (input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight}) (output : ο → V),
    (linearMatrixAdditionMinimum (linearGraphPathMatrix weight (fun i => (input i).val) output) : ℤ) ≤
      linearGraphAdditions weight

/-- Reversal supplies an actual trace computing the ordinary
transpose with count `a(A)+d_out-d_in`, when the graph's actual
outputs and inputs enumerate the matrix rows and columns. -/
abbrev LinearGraphTransposedMatrixProgram [Fintype ο] : Prop :=
  ∀ weight : V → V → ℝ, acyclicLinearWeights weight →
  ∀ (input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight})
    (output : ο ≃ {vertex // vertex ∈ linearGraphOutputs weight}) (matrix : Matrix ο ι ℝ),
    linearGraphPathMatrix weight (fun i => (input i).val) (fun o => (output o).val) = matrix →
    ∃ count : ℕ, LinearMatrixProgram matrix.transpose count ∧
      (count : ℤ) = linearGraphAdditions weight + Fintype.card ο - Fintype.card ι

/-- The source transposition inequality for a given graph
algorithm, with the target minimum taken over all actual traces.
No optimal-graph or arbitrary-trace normalization is presumed. -/
abbrev LinearGraphTransposeMatrixMinimumBound [Fintype ο] : Prop :=
  ∀ weight : V → V → ℝ, acyclicLinearWeights weight →
  ∀ (input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight})
    (output : ο ≃ {vertex // vertex ∈ linearGraphOutputs weight}) (matrix : Matrix ο ι ℝ),
    linearGraphPathMatrix weight (fun i => (input i).val) (fun o => (output o).val) = matrix →
    (linearMatrixAdditionMinimum matrix.transpose : ℤ) ≤
      linearGraphAdditions weight + Fintype.card ο - Fintype.card ι

end MachineProofs.Arithmetic.Statements
