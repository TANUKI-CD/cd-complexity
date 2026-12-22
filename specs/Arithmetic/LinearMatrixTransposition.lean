module

public import specs.Arithmetic.LinearTraceGraphs

/-!
# Source graph minima, real trace minima and matrix transposition

Source: `sources/literature/KKB1986/paper.pdf`, Theorem 2,
printed p. 7, over arbitrary commutative rings. Its real case is used by
`sources/literature/FastCD2026/paper.pdf`, Proposition 4.1,
p. 10. The source graph minimum is formalized in its full coefficient-ring
generality. Over the reals it equals the minimum over actual semantic
linear traces, with copying, reuse and fixed scaling free.
Both source hypotheses, no zero rows and no zero columns,
are explicit. The trace-to-graph conversion, exact-output
normalization, graph reversal and graph-to-trace construction
are proved separately and are used to obtain these results.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w
variable {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}

/-- KKB Definitions 1, 4 and 6: a finite acyclic weighted graph
whose actual sources and sinks enumerate the input and output
indices, whose path matrix is the requested matrix, and whose
literal addition count is `count`. Coefficients lie in the source's
arbitrary commutative ring. -/
def KKBMatrixGraphProgram (matrix : Matrix ο ι R) (count : ℕ) : Prop :=
  ∃ (V : Type (max v w)) (finite : Fintype V),
    letI := finite
    ∃ (weight : V → V → R), acyclicLinearWeights weight ∧
      ∃ (input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight})
        (output : ο ≃ {vertex // vertex ∈ linearGraphOutputs weight}),
        linearGraphPathMatrix weight (fun i => (input i).val) (fun o => (output o).val) = matrix ∧
        linearGraphAdditions weight = (count : ℤ)

/-- KKB Definition 7's graph-algorithm minimum `μ(Mx)`, in the
source coefficient ring. Attainment is proved under Theorem 2's
hypotheses, and the real case is compared with semantic traces. -/
noncomputable def kkbGraphAdditionMinimum (matrix : Matrix ο ι R) : ℕ :=
  sInf {count : ℕ | KKBMatrixGraphProgram matrix count}

/-- The direct two-layer graph for a matrix: input `i` has an
edge of weight `M(o,i)` to output `o`, and there are no other
edges. This witnesses nonemptiness of the source minimum. -/
def kkbDirectMatrixWeights (matrix : Matrix ο ι R) : (ι ⊕ ο) → (ι ⊕ ο) → R
  | .inl i, .inr o => matrix o i
  | _, _ => 0

namespace Statements

/-- The direct two-layer matrix graph is acyclic. -/
abbrev KKBDirectMatrixAcyclic : Prop := ∀ matrix : Matrix ο ι R,
  acyclicLinearWeights (kkbDirectMatrixWeights matrix)

/-- The direct graph's path matrix is exactly the requested
matrix, including zero entries and rectangular dimensions. -/
abbrev KKBDirectMatrixPathMatrix [Fintype ι] [Fintype ο] : Prop := ∀ matrix : Matrix ο ι R,
  linearGraphPathMatrix (kkbDirectMatrixWeights matrix) Sum.inl Sum.inr = matrix

/-- Nonzero rows and columns make the two direct layers
precisely the actual input and output vertex sets. -/
abbrev KKBDirectMatrixEndpoints [Fintype ι] [Fintype ο] : Prop := ∀ matrix : Matrix ο ι R,
  (∀ output, ∃ input, matrix output input ≠ 0) →
  (∀ input, ∃ output, matrix output input ≠ 0) →
  ∃ (input : ι ≃ {vertex // vertex ∈ linearGraphInputs (kkbDirectMatrixWeights matrix)})
    (output : ο ≃ {vertex // vertex ∈ linearGraphOutputs (kkbDirectMatrixWeights matrix)}),
    (∀ i, (input i).val = Sum.inl i) ∧ (∀ o, (output o).val = Sum.inr o)

/-- A finite source graph exists for every matrix in the
domain of Theorem 2, over any commutative coefficient ring. -/
abbrev KKBGraphProgramExists [Fintype ι] [Fintype ο] : Prop := ∀ matrix : Matrix ο ι R,
  (∀ output, ∃ input, matrix output input ≠ 0) →
  (∀ input, ∃ output, matrix output input ≠ 0) →
  ∃ count : ℕ, KKBMatrixGraphProgram matrix count

/-- Reversing a graph gives an actual graph program for the
transpose, with the source's exact row-minus-column change. -/
abbrev KKBGraphProgramTranspose [Fintype ι] [Fintype ο] : Prop :=
  ∀ (matrix : Matrix ο ι R) (count : ℕ), KKBMatrixGraphProgram matrix count →
  ∃ transposedCount : ℕ, KKBMatrixGraphProgram matrix.transpose transposedCount ∧
    (transposedCount : ℤ) = (count : ℤ) + Fintype.card ο - Fintype.card ι

/-- Every literal KKB graph algorithm yields an actual semantic
linear trace with the same addition count and the same matrix. -/
abbrev KKBGraphProgramTrace [Fintype ι] : Prop := ∀ (matrix : Matrix ο ι ℝ) (count : ℕ),
  KKBMatrixGraphProgram matrix count → LinearMatrixProgram matrix count

/-- Under the source's nonzero-row and nonzero-column conditions,
every semantic trace yields a literal KKB graph algorithm with
no larger count. Both finite index assumptions are explicit. -/
abbrev LinearMatrixProgramKKBGraph [Fintype ι] [Fintype ο] : Prop :=
  ∀ matrix : Matrix ο ι ℝ,
    (∀ output, ∃ input, matrix output input ≠ 0) →
    (∀ input, ∃ output, matrix output input ≠ 0) → ∀ count : ℕ,
    LinearMatrixProgram matrix count →
      ∃ graphCount : ℕ, KKBMatrixGraphProgram matrix graphCount ∧ graphCount ≤ count

/-- The source minimum is realized by an actual graph algorithm;
its defining class is nonempty under Theorem 2's hypotheses. -/
abbrev KKBGraphMinimumAttained [Fintype ι] [Fintype ο] : Prop := ∀ matrix : Matrix ο ι R,
  (∀ output, ∃ input, matrix output input ≠ 0) →
  (∀ input, ∃ output, matrix output input ≠ 0) →
  KKBMatrixGraphProgram matrix (kkbGraphAdditionMinimum matrix)

/-- The graph minimum in the paper equals the trace minimum used
by the arithmetic lower-bound development, for nonzero rows and
columns. This explicitly justifies the two computation models. -/
abbrev KKBGraphMinimumEqTrace [Fintype ι] [Fintype ο] : Prop := ∀ matrix : Matrix ο ι ℝ,
  (∀ output, ∃ input, matrix output input ≠ 0) →
  (∀ input, ∃ output, matrix output input ≠ 0) →
  kkbGraphAdditionMinimum matrix = linearMatrixAdditionMinimum matrix

/-- KKB Theorem 2, printed p. 7, with the source's graph minimum
and its displayed transpose-plus-rows-minus-columns convention.
The coefficient ring has the full generality stated in the source. -/
abbrev KKBGraphTransposeMinimum [Fintype ι] [Fintype ο] : Prop := ∀ matrix : Matrix ο ι R,
  (∀ output, ∃ input, matrix output input ≠ 0) →
  (∀ input, ∃ output, matrix output input ≠ 0) →
  (kkbGraphAdditionMinimum matrix.transpose : ℤ) =
    (kkbGraphAdditionMinimum matrix : ℤ) + Fintype.card ο - Fintype.card ι

variable [Fintype ι] [Fintype ο]

/-- The first source inequality, applied to an attained
optimal trace for the original matrix. -/
abbrev LinearMatrixTransposeMinimumLe : Prop := ∀ matrix : Matrix ο ι ℝ,
  (∀ output, ∃ input, matrix output input ≠ 0) →
  (∀ input, ∃ output, matrix output input ≠ 0) →
  (linearMatrixAdditionMinimum matrix.transpose : ℤ) ≤
    (linearMatrixAdditionMinimum matrix : ℤ) + Fintype.card ο - Fintype.card ι

/-- The exact transposition principle used in Proposition
4.1: `a(Jᵀ)=a(J)+d_out-d_in`. Applying the first inequality
in both directions proves equality of the actual minima. -/
abbrev LinearMatrixTransposeMinimum : Prop := ∀ matrix : Matrix ο ι ℝ,
  (∀ output, ∃ input, matrix output input ≠ 0) →
  (∀ input, ∃ output, matrix output input ≠ 0) →
  (linearMatrixAdditionMinimum matrix.transpose : ℤ) =
    (linearMatrixAdditionMinimum matrix : ℤ) + Fintype.card ο - Fintype.card ι

/-- An equivalent difference form of Theorem 2:
`μ(Mx)-μ(Mᵀy)=d_in-d_out`. -/
abbrev LinearMatrixMinimumDifference : Prop := ∀ matrix : Matrix ο ι ℝ,
  (∀ output, ∃ input, matrix output input ≠ 0) →
  (∀ input, ∃ output, matrix output input ≠ 0) →
  (linearMatrixAdditionMinimum matrix : ℤ) - (linearMatrixAdditionMinimum matrix.transpose : ℤ) =
    (Fintype.card ι : ℤ) - Fintype.card ο

/-- Every original trace admits an actual transpose trace
with at most its addition count plus `d_out-d_in`. Thus the
comparison concerns available computations, not only infima. -/
abbrev LinearMatrixTransposeProgram : Prop := ∀ matrix : Matrix ο ι ℝ,
  (∀ output, ∃ input, matrix output input ≠ 0) →
  (∀ input, ∃ output, matrix output input ≠ 0) → ∀ count : ℕ,
  LinearMatrixProgram matrix count → ∃ transposedCount : ℕ,
    LinearMatrixProgram matrix.transpose transposedCount ∧
    (transposedCount : ℤ) ≤ (count : ℤ) + Fintype.card ο - Fintype.card ι

end Statements
end MachineProofs.Arithmetic
