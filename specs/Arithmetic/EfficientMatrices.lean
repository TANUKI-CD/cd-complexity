module

public import specs.Arithmetic.Matrices
public import specs.Arithmetic.LinearCounts

/-!
# Fixed linear forms with the source's exact arithmetic counts

Source: `sources/2609.11588/main.tex`, "Arithmetic in S" and the
input-form/output-reconstruction rows in Theorem `thm:arithmetic`.
Each nonempty row first computes its fixed multiples, copies one
term into the accumulator, and adds the remaining terms. Thus a row
with `d` terms uses exactly `d` fixed products and `d-1` additions.

`read o i` selects the original input port for term `i` of row `o`.
It permits the paper's separate forms on many coefficient arrays
without evaluating a dense matrix over unrelated coordinates.
All rows share one term buffer; correctness includes arbitrary old
writable values, and the compiled storage includes the constant pool.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z

/-- Form every fixed multiple for one row from its selected
original input coordinates, using the shared column-size buffer. -/
noncomputable def efficientMatrixScale {α : Type v} {κ : Type z} {ο : Type w} [Fintype κ]
    (read : ο → κ → α) (o : ο) : Schedule α (MatrixRegisters κ ο) (Option (ο × κ)) :=
  placedArray (fun i => .inl (read o i)) Sum.inr (id : Option (ο × κ) → Option (ο × κ))
    Finset.univ.toList (fun i => (InputOperation.scale (some (o, i)) i : InputOperation κ (Option (ο × κ))))

/-- Copy one computed term, then add precisely the remaining
terms. The chosen pivot witnesses that the column set is nonempty. -/
noncomputable def efficientMatrixRow {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [DecidableEq κ] (pivot : κ) (read : ο → κ → α) (o : ο) :
    Schedule α (MatrixRegisters κ ο) (Option (ο × κ)) :=
  efficientMatrixScale read o ++ [.copy (.inl o) (.inr (.inr pivot))] ++
    accumulate (Finset.univ.erase pivot).toList (.inl o) (fun i => .inr (.inr i))

/-- Complete rows run sequentially and reuse the same buffer. -/
noncomputable def efficientMatrixRows {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [DecidableEq κ] (pivot : κ) (read : ο → κ → α) (keys : List ο) :
    Schedule α (MatrixRegisters κ ο) (Option (ο × κ)) := keys.flatMap (efficientMatrixRow pivot read)

/-- The compiled fixed-form program. Its matrix entries, shared
zero, output frame and one reused buffer are all counted in storage. -/
noncomputable def efficientMatrixProgram {R : Type u} [CommRing R] {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [DecidableEq κ] [Fintype ο] (pivot : κ) (read : ο → κ → α) (matrix : ο → κ → R) :
    Program R α ο :=
  assembleProgram (Fintype.equivFin (MatrixRegisters κ ο)) (Fintype.equivFin (Option (ο × κ)))
    (matrixConstants matrix) (efficientMatrixRows pivot read Finset.univ.toList) (fun o => .inr (.inl o))

/-- The fixed linear map realized by the evaluator, needed when
composing the source's separately prepared operands with child calls. -/
noncomputable def efficientMatrixMap {R : Type u} [CommRing R] {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] (read : ο → κ → α) (matrix : ο → κ → R) : (α → R) →ₗ[R] (ο → R) :=
  LinearMap.pi (fun o => ∑ i, matrix o i • (LinearMap.proj (read o i) : (α → R) →ₗ[R] R))

namespace Statements

/-- The shared term buffer contains each selected fixed multiple. -/
abbrev EfficientMatrixScaleCorrect {R : Type u} [CommRing R] {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [DecidableEq α] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (read : ο → κ → α) (matrix : ο → κ → R) (o : ο) (state : α ⊕ MatrixRegisters κ ο → R) (i : κ),
    Schedule.execute (matrixConstants matrix) (efficientMatrixScale read o) state (.inr (.inr i)) =
      matrix o i * state (.inl (read o i))

/-- Filling the buffer preserves every output cell. -/
abbrev EfficientMatrixScalePreservesOutput {R : Type u} [CommRing R] {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [DecidableEq α] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (read : ο → κ → α) (matrix : ο → κ → R) (o o' : ο) (state : α ⊕ MatrixRegisters κ ο → R),
    Schedule.execute (matrixConstants matrix) (efficientMatrixScale read o) state (.inr (.inl o')) = state (.inr (.inl o'))

/-- The scale phase has `(M,A,E)=(0,0,d)`. -/
abbrev EfficientMatrixScaleCounts {α : Type v} {κ : Type z} {ο : Type w} [Fintype κ] : Prop :=
  ∀ (read : ο → κ → α) (o : ο),
    (efficientMatrixScale read o).variableProducts = 0 ∧
    (efficientMatrixScale read o).additions = 0 ∧
    (efficientMatrixScale read o).fixedScalarProducts = Fintype.card κ

/-- A row evaluates its required linear form for arbitrary old
output and buffer contents, rather than assuming fresh workspace. -/
abbrev EfficientMatrixRowCorrect {R : Type u} [CommRing R] {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [DecidableEq α] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (pivot : κ) (read : ο → κ → α) (matrix : ο → κ → R) (o : ο) (state : α ⊕ MatrixRegisters κ ο → R),
    Schedule.execute (matrixConstants matrix) (efficientMatrixRow pivot read o) state (.inr (.inl o)) =
      ∑ i, matrix o i * state (.inl (read o i))

/-- A completed row preserves every other output, permitting the
shared term buffer to be overwritten by subsequent rows. -/
abbrev EfficientMatrixRowPreservesOther {R : Type u} [CommRing R] {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [DecidableEq α] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (pivot : κ) (read : ο → κ → α) (matrix : ο → κ → R) (o o' : ο), o' ≠ o →
    ∀ state : α ⊕ MatrixRegisters κ ο → R,
      Schedule.execute (matrixConstants matrix) (efficientMatrixRow pivot read o) state (.inr (.inl o')) = state (.inr (.inl o'))

/-- Exact source row counts `(0,d-1,d)` and total `2d-1`,
obtained from the actual emitted instructions. -/
abbrev EfficientMatrixRowCounts {α : Type v} {κ : Type z} {ο : Type w} [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (read : ο → κ → α) (o : ο),
    (efficientMatrixRow pivot read o).cost = 2 * Fintype.card κ - 1 ∧
    (efficientMatrixRow pivot read o).variableProducts = 0 ∧
    (efficientMatrixRow pivot read o).additions = Fintype.card κ - 1 ∧
    (efficientMatrixRow pivot read o).fixedScalarProducts = Fintype.card κ

/-- Every listed output has its row value; unlisted outputs retain
their old values. Repeated rows are allowed. -/
abbrev EfficientMatrixRowsCorrect {R : Type u} [CommRing R] {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [DecidableEq α] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (pivot : κ) (read : ο → κ → α) (matrix : ο → κ → R) (keys : List ο)
    (state : α ⊕ MatrixRegisters κ ο → R) (o : ο),
    Schedule.execute (matrixConstants matrix) (efficientMatrixRows pivot read keys) state (.inr (.inl o)) =
      if o ∈ keys then ∑ i, matrix o i * state (.inl (read o i)) else state (.inr (.inl o))

/-- Exact work for a list of rows, with one buffer shared by all. -/
abbrev EfficientMatrixRowsCounts {α : Type v} {κ : Type z} {ο : Type w} [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (read : ο → κ → α) (keys : List ο),
    (efficientMatrixRows pivot read keys).cost = keys.length * (2 * Fintype.card κ - 1) ∧
    (efficientMatrixRows pivot read keys).variableProducts = 0 ∧
    (efficientMatrixRows pivot read keys).additions = keys.length * (Fintype.card κ - 1) ∧
    (efficientMatrixRows pivot read keys).fixedScalarProducts = keys.length * Fintype.card κ

/-- Complete execution correctness, exact separate and total
counts, and full auxiliary storage for the compiled program. -/
abbrev EfficientMatrixProgramCorrect {R : Type u} [CommRing R] {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [Fintype ο] [DecidableEq α] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (pivot : κ) (read : ο → κ → α) (matrix : ο → κ → R),
    (efficientMatrixProgram pivot read matrix).Computes (fun input o => ∑ i, matrix o i * input (read o i)) ∧
    (efficientMatrixProgram pivot read matrix).cost = Fintype.card ο * (2 * Fintype.card κ - 1) ∧
    (efficientMatrixProgram pivot read matrix).variableProducts = 0 ∧
    (efficientMatrixProgram pivot read matrix).additions = Fintype.card ο * (Fintype.card κ - 1) ∧
    (efficientMatrixProgram pivot read matrix).fixedScalarProducts = Fintype.card ο * Fintype.card κ ∧
    (efficientMatrixProgram pivot read matrix).auxiliaryStorage =
      Fintype.card ο * Fintype.card κ + Fintype.card ο + Fintype.card κ + 1

/-- Fixed linear stages on two-operand ports introduce no new
variable products and preserve separated-product certificates. -/
abbrev EfficientMatrixProgramSeparated {R : Type u} [CommRing R] {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [Fintype ο] [DecidableEq α] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (pivot : κ) (read : ο → κ → Bool × α) (matrix : ο → κ → R),
    (efficientMatrixProgram pivot read matrix).SeparatedProducts

/-- The actual program computes the bundled fixed linear map,
so the existing separated-call composition law applies to these forms. -/
abbrev EfficientMatrixProgramComputesLinearMap {R : Type u} [CommRing R] {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [Fintype ο] [DecidableEq α] [DecidableEq κ] [DecidableEq ο] : Prop :=
  ∀ (pivot : κ) (read : ο → κ → α) (matrix : ο → κ → R),
    (efficientMatrixProgram pivot read matrix).Computes (efficientMatrixMap read matrix)

/-- The source's single fixed linear form has an actual program
with exactly `(M,A,E)=(0,d-1,d)` and all auxiliary data counted. -/
abbrev EfficientLinearForm {R : Type u} [CommRing R] {κ : Type z} [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (_pivot : κ) (weight : κ → R), ∃ p : Program R κ Unit,
    p.Computes (fun input _ => ∑ i, weight i * input i) ∧ p.variableProducts = 0 ∧
    p.additions = Fintype.card κ - 1 ∧ p.fixedScalarProducts = Fintype.card κ ∧
    p.cost = 2 * Fintype.card κ - 1 ∧ p.auxiliaryStorage = 2 * Fintype.card κ + 2

end Statements
end MachineProofs.Arithmetic
