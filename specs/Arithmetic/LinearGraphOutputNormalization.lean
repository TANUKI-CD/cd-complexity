module

public import specs.Arithmetic.LinearGraphLeafCopies
public import specs.Arithmetic.LinearGraphMatrixPrograms

/-!
# Normalizing a graph's requested output vector

Source: `sources/literature/KKB1986/paper.pdf`, Note 1 after
Definition 6 and Theorem 2, printed pp. 6–7. First attach
free leaves for every requested occurrence, then retain only
their ancestors. This permits repeated requests and interior
computed forms. If every selected matrix column is nonzero,
all original inputs survive. The resulting algorithm has
exactly the requested output vector, the same matrix, and
no larger arithmetic counts. Its reversal gives the source
transpose inequality for any such original graph algorithm.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe u v w z
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V] {ο : Type w} [Fintype ο]

/-- A copy leaf has exactly the coefficient of its selected
old vertex for every original source input. -/
abbrev LinearGraphLeafCopySourceCoefficient [Nontrivial R] : Prop :=
  ∀ (weight : V → V → R) (selected : ο → V), acyclicLinearWeights weight →
  ∀ (source : V) (o : ο), source ∈ linearGraphInputs weight →
    linearGraphPathCoefficient (linearGraphLeafCopyWeights weight selected) (.inl source) (.inr o) =
      linearGraphPathCoefficient weight source (selected o)

/-- Original source indexings lift bijectively to the
augmented graph: none of the new copy leaves is an input. -/
abbrev LinearGraphLeafCopyInputIndexing {ι : Type z} [Nontrivial R] : Prop :=
  ∀ (weight : V → V → R) (selected : ο → V)
    (input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight}),
    ∃ input' : ι ≃ {vertex // vertex ∈ linearGraphInputs (linearGraphLeafCopyWeights weight selected)},
      ∀ i, (input' i).val = Sum.inl (input i).val

/-- All selected matrix rows are preserved by attaching
their separate copy leaves, including repeated selections. -/
abbrev LinearGraphLeafCopyMatrix {ι : Type z} [Nontrivial R] : Prop :=
  ∀ (weight : V → V → R) (selected : ο → V), acyclicLinearWeights weight →
  ∀ input : ι → V, (∀ i, input i ∈ linearGraphInputs weight) →
    linearGraphPathMatrix (linearGraphLeafCopyWeights weight selected) (fun i => .inl (input i)) Sum.inr =
      linearGraphPathMatrix weight input selected

/-- Exact-output normalization used in Theorem 2: requested
forms can occur anywhere and can repeat. Nonzero selected
columns preserve every input. The explicit resulting source
and output bijections recover the same selected matrix. -/
abbrev LinearGraphNormalizeOutputs {ι : Type z} [Nontrivial R] : Prop := by
  classical
  exact ∀ weight : V → V → R, acyclicLinearWeights weight →
  ∀ (input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight}) (selected : ο → V),
    (∀ i, ∃ o, linearGraphPathCoefficient weight (input i).val (selected o) ≠ 0) →
    let copied := linearGraphLeafCopyWeights weight selected
    let active := linearGraphOutputAncestors copied (linearGraphRequestedVertices (Sum.inr : ο → V ⊕ ο))
    let normalized := linearGraphRestrictedWeights copied active
    ∃ (input' : ι ≃ {vertex // vertex ∈ linearGraphInputs normalized})
      (output' : ο ≃ {vertex // vertex ∈ linearGraphOutputs normalized}),
      acyclicLinearWeights normalized ∧
      (∀ i, (input' i).val.val = Sum.inl (input i).val) ∧
      (∀ o, (output' o).val.val = Sum.inr o) ∧
      linearGraphPathMatrix normalized (fun i => (input' i).val) (fun o => (output' o).val) =
        linearGraphPathMatrix weight (fun i => (input i).val) selected ∧
      linearGraphAdditions normalized ≤ linearGraphAdditions weight ∧
      linearGraphScalarProducts normalized ≤ linearGraphScalarProducts weight

/-- A graph computing any requested matrix with nonzero
columns can be normalized and reversed to give this bound
on the actual minimum transpose trace. The arbitrary-trace
to-graph conversion is still required for unrestricted duality. -/
abbrev LinearGraphNormalizedTransposeMinimumBound {ι : Type z} [Fintype ι] : Prop :=
  ∀ weight : V → V → ℝ, acyclicLinearWeights weight →
  ∀ (input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight}) (selected : ο → V),
    (∀ i, ∃ o, linearGraphPathCoefficient weight (input i).val (selected o) ≠ 0) →
    (linearMatrixAdditionMinimum (Matrix.transpose (linearGraphPathMatrix weight (fun i => (input i).val) selected)) : ℤ) ≤
      linearGraphAdditions weight + Fintype.card ο - Fintype.card ι

end MachineProofs.Arithmetic.Statements
