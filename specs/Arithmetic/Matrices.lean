module

public import specs.Arithmetic.Reduction
public import Mathlib.Data.Fintype.Prod

/-!
# Fixed matrix evaluation with reused temporary storage

Source: `sources/2609.11588/main.tex`, "Arithmetic in S" and the input
forms and output reconstruction in the proof of Theorem `thm:arithmetic`.
All these steps are fixed linear maps between finite coordinate arrays.

One row scales the original input into a reusable term buffer, clears
its output coefficient, and sums those terms. Rows execute sequentially
and share that buffer. The matrix entries and one zero are the entire
constant pool. Both the buffer and every symbolic output cell are
included in the compiled auxiliary-storage count.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z

/-- Matrix output cells and one shared input-size term buffer. -/
abbrev MatrixRegisters (ι : Type v) (ο : Type w) := ο ⊕ ι

/-- The one zero constant and the fixed matrix entries. -/
def matrixConstants {R : Type u} [Zero R] {ι : Type v} {ο : Type w}
    (matrix : ο → ι → R) : Option (ο × ι) → R :=
  fun k => k.elim 0 (fun oi => matrix oi.1 oi.2)

/-- Compute one row's fixed multiples in the shared term buffer. -/
noncomputable def matrixScale {ι : Type v} {ο : Type w} [Fintype ι] (o : ο) :
    Schedule ι (MatrixRegisters ι ο) (Option (ο × ι)) :=
  placedArray Sum.inl Sum.inr (id : Option (ο × ι) → Option (ο × ι)) Finset.univ.toList
    (fun i => (InputOperation.scale (some (o, i)) i : InputOperation ι (Option (ο × ι))))

/-- Complete evaluation of one matrix row, including initialization. -/
noncomputable def matrixRow {ι : Type v} {ο : Type w} [Fintype ι] (o : ο) :
    Schedule ι (MatrixRegisters ι ο) (Option (ο × ι)) :=
  matrixScale o ++ [.constant (.inl o) none] ++
    accumulate Finset.univ.toList (.inl o) (fun i => .inr (.inr i))

/-- Evaluate a list of matrix rows, sharing the same buffer. -/
noncomputable def matrixRows {ι : Type v} {ο : Type w} [Fintype ι] (keys : List ο) :
    Schedule ι (MatrixRegisters ι ο) (Option (ο × ι)) :=
  keys.flatMap matrixRow

/-- The complete matrix program, with all fixed matrix entries counted. -/
noncomputable def matrixProgram {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [Fintype ι] [Fintype ο] (matrix : ο → ι → R) : Program R ι ο :=
  assembleProgram (Fintype.equivFin (MatrixRegisters ι ο)) (Fintype.equivFin (Option (ο × ι)))
    (matrixConstants matrix) (matrixRows Finset.univ.toList) (fun o => .inr (.inl o))

namespace Statements

/-- Each buffer entry contains the row's prescribed fixed multiple
of its original read-only input coordinate. -/
abbrev MatrixScaleCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [Fintype ι] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (matrix : ο → ι → R) (o : ο) (state : (ι ⊕ MatrixRegisters ι ο) → R) (i : ι),
    Schedule.execute (matrixConstants matrix) (matrixScale o) state (.inr (.inr i)) =
      matrix o i * state (.inl i)

/-- Filling a row's term buffer preserves every output cell. -/
abbrev MatrixScalePreservesOutput {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [Fintype ι] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (matrix : ο → ι → R) (o o' : ο) (state : (ι ⊕ MatrixRegisters ι ο) → R),
    Schedule.execute (matrixConstants matrix) (matrixScale o) state (.inr (.inl o')) = state (.inr (.inl o'))

/-- A row computes its linear form regardless of old buffer/output values. -/
abbrev MatrixRowCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [Fintype ι] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (matrix : ο → ι → R) (o : ο) (state : (ι ⊕ MatrixRegisters ι ο) → R),
    Schedule.execute (matrixConstants matrix) (matrixRow o) state (.inr (.inl o)) =
      ∑ i, matrix o i * state (.inl i)

/-- A row preserves every other output, allowing the term buffer
to be reused as rows are completed. -/
abbrev MatrixRowPreservesOther {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [Fintype ι] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (matrix : ο → ι → R) (o o' : ο), o' ≠ o → ∀ state : (ι ⊕ MatrixRegisters ι ο) → R,
    Schedule.execute (matrixConstants matrix) (matrixRow o) state (.inr (.inl o')) = state (.inr (.inl o'))

/-- One fixed multiplication and one accumulator addition per input
coordinate; no row performs a variable-variable multiplication. -/
abbrev MatrixRowCounts {ι : Type v} {ο : Type w} [Fintype ι] : Prop := ∀ o : ο,
  Schedule.cost (matrixRow (ι := ι) o) = 2 * Fintype.card ι ∧
    Schedule.variableProducts (matrixRow (ι := ι) o) = 0

/-- Every listed output has its row value; unlisted outputs retain
their prior values. Repeated row keys are also permitted. -/
abbrev MatrixRowsCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [Fintype ι] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (matrix : ο → ι → R) (keys : List ο) (state : (ι ⊕ MatrixRegisters ι ο) → R) (o : ο),
    Schedule.execute (matrixConstants matrix) (matrixRows keys) state (.inr (.inl o)) =
      if o ∈ keys then ∑ i, matrix o i * state (.inl i) else state (.inr (.inl o))

/-- Exact counts of the sequential list of row evaluations. -/
abbrev MatrixRowsCounts {ι : Type v} {ο : Type w} [Fintype ι] : Prop := ∀ keys : List ο,
  Schedule.cost (matrixRows (ι := ι) keys) = keys.length * (2 * Fintype.card ι) ∧
    Schedule.variableProducts (matrixRows (ι := ι) keys) = 0

/-- The fixed-matrix arithmetic program computes its specified linear
map, uses exactly `2·rows·columns` operations, and accounts for the
matrix pool, output frame, and single reused buffer in storage. -/
abbrev MatrixProgramCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop := ∀ matrix : ο → ι → R,
  (matrixProgram matrix).Computes (fun input o => ∑ i, matrix o i * input i) ∧
  (matrixProgram matrix).cost = 2 * Fintype.card ο * Fintype.card ι ∧
  (matrixProgram matrix).variableProducts = 0 ∧
  (matrixProgram matrix).auxiliaryStorage =
    Fintype.card ο * Fintype.card ι + Fintype.card ο + Fintype.card ι + 1

/-- Fixed matrix stages on binary inputs introduce no new variable
products and preserve the main theorem's separated-product requirement. -/
abbrev MatrixProgramSeparated {R : Type u} [CommRing R] {κ : Type z} {ο : Type w}
    [Fintype κ] [Fintype ο] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ matrix : ο → (Bool × κ) → R, (matrixProgram matrix).SeparatedProducts

end Statements
end MachineProofs.Arithmetic
