module

public import specs.Arithmetic.Matrices
public import Mathlib.LinearAlgebra.Pi

/-!
# Linear-size evaluation of sparse fixed linear maps

Source: `sources/2609.11588/main.tex`, preparation of the two recursive
operands and recombination in Algorithm `alg:multiplication`, and the
linear work per call in Theorem `thm:arithmetic`.

An edge specifies a single fixed matrix term: its output row, input
column, and coefficient. The program computes each edge term once and
then sums the terms assigned to each row. Costs depend on the number
of listed terms, without paying for unlisted zero matrix entries.
Different edges may have identical rows and columns; their contributions
are added, as required by fixed-table coefficient reconstruction.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z

/-- The term array and output array for a fixed sparse linear map. -/
abbrev SparseRegisters (ε : Type z) (ο : Type w) := ο ⊕ ε

/-- The finite list of terms belonging to a requested output row. -/
noncomputable def sparseKeys {ε : Type z} {ο : Type w} [Fintype ε] [DecidableEq ο]
    (row : ε → ο) (o : ο) : List ε :=
  (Finset.univ.filter (fun e => row e = o)).toList

/-- Compute all edge terms from the original read-only input array. -/
noncomputable def sparseScale {ι : Type v} {ο : Type w} {ε : Type z} [Fintype ε]
    (column : ε → ι) : Schedule ι (SparseRegisters ε ο) (Option ε) :=
  placedArray Sum.inl Sum.inr id Finset.univ.toList
    (fun e => (InputOperation.scale (some e) (column e) : InputOperation ι (Option ε)))

/-- Clear one output and sum precisely its listed terms. -/
noncomputable def sparseRow {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [DecidableEq ο] (row : ε → ο) (o : ο) :
    Schedule ι (SparseRegisters ε ο) (Option ε) :=
  [.constant (.inl o) none] ++ accumulate (sparseKeys row o) (.inl o) (fun e => .inr (.inr e))

/-- Sum a list of rows after the shared term array has been prepared. -/
noncomputable def sparseRows {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [DecidableEq ο] (row : ε → ο) (keys : List ο) :
    Schedule ι (SparseRegisters ε ο) (Option ε) :=
  keys.flatMap (sparseRow row)

/-- The complete fixed sparse linear-map schedule. -/
noncomputable def sparseSchedule {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [Fintype ο] [DecidableEq ο] (row : ε → ο) (column : ε → ι) :
    Schedule ι (SparseRegisters ε ο) (Option ε) :=
  sparseScale column ++ sparseRows row Finset.univ.toList

/-- Compile the sparse map with all edge coefficients, its zero,
and its term/output frames accounted for in auxiliary storage. -/
noncomputable def sparseProgram {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [Fintype ο] [DecidableEq ο] (row : ε → ο) (column : ε → ι) (weight : ε → R) :
    Program R ι ο :=
  assembleProgram (Fintype.equivFin (SparseRegisters ε ο)) (Fintype.equivFin (Option ε))
    (dotConstants weight) (sparseSchedule row column) (fun o => .inr (.inl o))

/-- The same fixed sparse map as an `R`-linear map. Its explicit
linear forms are used when composing separated-product certificates
through recursive operand preparation. -/
noncomputable def sparseLinearMap {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [DecidableEq ο] (row : ε → ο) (column : ε → ι) (weight : ε → R) :
    (ι → R) →ₗ[R] (ο → R) :=
  LinearMap.pi (fun o => ((sparseKeys row o).map
    (fun e => weight e • (LinearMap.proj (column e) : (ι → R) →ₗ[R] R))).sum)

namespace Statements

/-- Each listed term belongs to exactly one row, so summing support
sizes over all output rows counts the edges once. -/
abbrev SparseSupportCount {ο : Type w} {ε : Type z} [Fintype ε] [Fintype ο] [DecidableEq ο] : Prop :=
  ∀ row : ε → ο, ∑ o, (sparseKeys row o).length = Fintype.card ε

/-- The scaling phase computes each fixed edge term exactly once. -/
abbrev SparseScaleCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] : Prop :=
  ∀ (column : ε → ι) (weight : ε → R) (state : (ι ⊕ SparseRegisters ε ο) → R) (e : ε),
    Schedule.execute (dotConstants weight) (sparseScale column) state (.inr (.inr e)) =
      weight e * state (.inl (column e))

/-- Row reduction produces its assigned sum from arbitrary old output values. -/
abbrev SparseRowCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] : Prop :=
  ∀ (row : ε → ο) (weight : ε → R) (o : ο) (state : (ι ⊕ SparseRegisters ε ο) → R),
    Schedule.execute (dotConstants weight) (sparseRow row o) state (.inr (.inl o)) =
      ((sparseKeys row o).map (fun e => state (.inr (.inr e)))).sum

/-- Reducing a row preserves the entire shared term array. -/
abbrev SparseRowPreservesTerms {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] : Prop :=
  ∀ (row : ε → ο) (weight : ε → R) (o : ο) (state : (ι ⊕ SparseRegisters ε ο) → R) (e : ε),
    Schedule.execute (dotConstants weight) (sparseRow row o) state (.inr (.inr e)) = state (.inr (.inr e))

/-- Reducing a row preserves every other output row. -/
abbrev SparseRowPreservesOther {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] : Prop :=
  ∀ (row : ε → ο) (weight : ε → R) (o o' : ο), o' ≠ o →
    ∀ state : (ι ⊕ SparseRegisters ε ο) → R,
      Schedule.execute (dotConstants weight) (sparseRow row o) state (.inr (.inl o')) = state (.inr (.inl o'))

/-- A listed row has its assigned sum; unlisted rows retain their old values. -/
abbrev SparseRowsCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] : Prop :=
  ∀ (row : ε → ο) (weight : ε → R) (keys : List ο) (state : (ι ⊕ SparseRegisters ε ο) → R) (o : ο),
    Schedule.execute (dotConstants weight) (sparseRows row keys) state (.inr (.inl o)) =
      if o ∈ keys then ((sparseKeys row o).map (fun e => state (.inr (.inr e)))).sum else state (.inr (.inl o))

/-- Exact count of a row's reductions: one addition per listed term. -/
abbrev SparseRowCounts {ι : Type v} {ο : Type w} {ε : Type z} [Fintype ε] [DecidableEq ο] : Prop :=
  ∀ (row : ε → ο) (o : ο), Schedule.cost (sparseRow (ι := ι) row o) = (sparseKeys row o).length ∧
    Schedule.variableProducts (sparseRow (ι := ι) row o) = 0

/-- Counts of a sequential list of reductions. -/
abbrev SparseRowsCounts {ι : Type v} {ο : Type w} {ε : Type z} [Fintype ε] [DecidableEq ο] : Prop :=
  ∀ (row : ε → ο) (keys : List ο),
    Schedule.cost (sparseRows (ι := ι) row keys) = (keys.map (fun o => (sparseKeys row o).length)).sum ∧
    Schedule.variableProducts (sparseRows (ι := ι) row keys) = 0

/-- The complete program computes the listed sparse map with exactly
two ring operations per term and auxiliary storage linear in the number
of terms and outputs. No variable multiplications are introduced. -/
abbrev SparseProgramCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [Fintype ο] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] : Prop :=
  ∀ (row : ε → ο) (column : ε → ι) (weight : ε → R),
    (sparseProgram row column weight).Computes
      (fun input o => ((sparseKeys row o).map (fun e => weight e * input (column e))).sum) ∧
    (sparseProgram row column weight).cost = 2 * Fintype.card ε ∧
    (sparseProgram row column weight).variableProducts = 0 ∧
    (sparseProgram row column weight).auxiliaryStorage = 2 * Fintype.card ε + Fintype.card ο + 1

/-- Evaluation of the bundled linear map is the specified finite
sparse sum, with coefficients independent of all input values. -/
abbrev SparseLinearMapApply {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [DecidableEq ο] : Prop :=
  ∀ (row : ε → ο) (column : ε → ι) (weight : ε → R) (input : ι → R) (o : ο),
    sparseLinearMap row column weight input o =
      ((sparseKeys row o).map (fun e => weight e * input (column e))).sum

/-- The concrete sparse program computes that fixed bundled linear
map, providing the exact linear transformations used by recursive calls. -/
abbrev SparseProgramLinear {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ε : Type z}
    [Fintype ε] [Fintype ο] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] : Prop :=
  ∀ (row : ε → ο) (column : ε → ι) (weight : ε → R),
    (sparseProgram row column weight).Computes (sparseLinearMap row column weight)

end Statements
end MachineProofs.Arithmetic
