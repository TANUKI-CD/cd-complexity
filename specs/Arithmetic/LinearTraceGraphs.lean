module

public import specs.Arithmetic.LinearFormGraphSteps
public import specs.Arithmetic.LinearGraphOutputNormalization

/-!
# Every linear trace has a graph with no larger addition count

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 9–10, and `sources/literature/KKB1986/paper.pdf`,
Definitions 1–2, 6–7 and Theorem 2, pp. 3–7. Convert the
actual semantic trace instruction by instruction, keeping all
nonzero available forms at graph vertices and preserving the
original independent inputs. Nonzero matrix rows permit
selection of exact output vertices. Nonzero columns then
permit the already proved output normalization and reversal.
Thus the graph transposition count applies to every trace,
including free scaling, zero initialization, copies and reuse.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe v w
variable {ι : Type v} [Fintype ι] {ο : Type w}

/-- Evaluating a row form on one independent basis vector
recovers its actual matrix entry. -/
abbrev LinearMatrixFormBasis : Prop := by
  classical
  exact ∀ (matrix : Matrix ο ι ℝ) (output : ο) (input : ι),
    linearMatrixForm matrix output (Pi.single input 1) = matrix output input

/-- A nonzero matrix row is a nonzero linear form, so it
must be represented by a graph vertex rather than the free zero. -/
abbrev LinearMatrixRowFormNonzero : Prop := ∀ (matrix : Matrix ο ι ℝ) (output : ο),
  (∃ input, matrix output input ≠ 0) → linearMatrixForm matrix output ≠ 0

/-- Every actual trace on independent original coordinates
has a valid weighted DAG representing its full available
history with no larger addition count. -/
abbrev LinearFormTraceGraph : Prop := ∀ (values : List ((ι → ℝ) →ₗ[ℝ] ℝ)) (count : ℕ),
  LinearFormProgram linearInputForms values count → ∃ graph : LinearFormGraph ι,
    graph.Realizes values ∧ graph.additions ≤ (count : ℤ)

/-- For nonzero rows, any matrix trace yields a graph with
the exact requested row forms, the same path matrix, and no
larger count. Requested vertices may be interior or repeated. -/
abbrev LinearMatrixProgramGraph : Prop := ∀ matrix : Matrix ο ι ℝ,
  (∀ output, ∃ input, matrix output input ≠ 0) → ∀ count : ℕ,
  LinearMatrixProgram matrix count → ∃ (graph : LinearFormGraph ι) (selected : ο → graph.Vertex),
    (∀ output, graph.form (selected output) = linearMatrixForm matrix output) ∧
    linearGraphPathMatrix graph.weight (fun i => (graph.input i).val) selected = matrix ∧
    graph.additions ≤ (count : ℤ)

/-- The source transposition inequality now holds for every
actual input trace, with the exact row-minus-column count
change and no assumed graph realization or normalization. -/
abbrev LinearMatrixProgramTransposeBound [Fintype ο] : Prop := ∀ matrix : Matrix ο ι ℝ,
  (∀ output, ∃ input, matrix output input ≠ 0) →
  (∀ input, ∃ output, matrix output input ≠ 0) → ∀ count : ℕ,
  LinearMatrixProgram matrix count →
    (linearMatrixAdditionMinimum matrix.transpose : ℤ) ≤
      (count : ℤ) + Fintype.card ο - Fintype.card ι

end MachineProofs.Arithmetic.Statements
