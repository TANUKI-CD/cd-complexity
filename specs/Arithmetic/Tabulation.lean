module

public import specs.Arithmetic.Schedules
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Prod

/-!
# Elementary array schedules

Implementation of the coordinatewise additions, subtractions,
scalar multiplications, products, copies, and constants used in
`sources/2609.11588/main.tex`, Algorithm `alg:multiplication` and
the work-per-call counts of Section 4, and in the butterfly transforms
of `sources/quasilinear-loop-algebras/main.tex`, Algorithm `alg:loop`.

Each row reads its operands from input ports and writes one output.
The correctness statement allows any initial writable state, which is
needed when a recursive schedule reuses memory. The generated programs
have no temporary registers and store fixed data only in the shared pool.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z t v' w' z'

/-- One elementary row of an array operation. Every operand is an
input-port index; `χ` indexes fixed coefficients in the shared pool. -/
inductive InputOperation (ι : Type v) (χ : Type z) where
  | constant (coefficient : χ)
  | copy (src : ι)
  | add (src₁ src₂ : ι)
  | subtract (src₁ src₂ : ι)
  | multiply (src₁ src₂ : ι)
  | scale (coefficient : χ) (src : ι)

/-- The ring-valued meaning of an elementary row. -/
def InputOperation.eval {R : Type u} [CommRing R] {ι : Type v} {χ : Type z}
    (constants : χ → R) (input : ι → R) : InputOperation ι χ → R
  | .constant c => constants c
  | .copy a => input a
  | .add a b => input a + input b
  | .subtract a b => input a - input b
  | .multiply a b => input a * input b
  | .scale c a => constants c * input a

/-- Emit the row as one actual machine instruction, using read-only
input addresses for its operands and the specified writable destination. -/
def InputOperation.emit {ι : Type v} {χ : Type z} {σ : Type w}
    (destination : σ) : InputOperation ι χ → Instruction ι σ χ
  | .constant c => .constant destination c
  | .copy a => .copy destination (.inl a)
  | .add a b => .add destination (.inl a) (.inl b)
  | .subtract a b => .subtract destination (.inl a) (.inl b)
  | .multiply a b => .multiply destination (.inl a) (.inl b)
  | .scale c a => .scale destination c (.inl a)

/-- Ring-operation cost of an elementary row, in the source's arithmetic model. -/
def InputOperation.cost {ι : Type v} {χ : Type z} : InputOperation ι χ → ℕ
  | .constant _ | .copy _ => 0
  | _ => 1

/-- Count of variable-variable multiplications in one elementary row. -/
def InputOperation.variableProducts {ι : Type v} {χ : Type z} : InputOperation ι χ → ℕ
  | .multiply _ _ => 1
  | _ => 0

/-- Execute the rows in a specified order. The destination map is
separate from the rows so the same array schedule can be placed in a
larger frame without changing the arithmetic being performed. -/
def tabulateSchedule {ι : Type v} {χ : Type z} {β : Type t} {σ : Type w}
    (keys : List β) (destination : β → σ) (rows : β → InputOperation ι χ) : Schedule ι σ χ :=
  keys.map fun key => (rows key).emit (destination key)

/-- Place an entire elementary array operation in a parent frame.
All coefficients are references into the parent's shared pool. -/
def placedArray {ι : Type v} {χ : Type z} {β : Type t}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}
    (inputs : ι → ι' ⊕ σ') (work : β → σ') (coefficients : χ → χ')
    (keys : List β) (rows : β → InputOperation ι χ) : Schedule ι' σ' χ' :=
  (tabulateSchedule keys id rows).map (Instruction.place inputs work coefficients)

/-- A complete array program: one row for each output index, no
temporary registers, and precisely the supplied shared coefficient pool. -/
noncomputable def tabulateProgram {R : Type u} {ι : Type v} {ο : Type w} [Fintype ο]
    (count : ℕ) (constants : Fin count → R) (rows : ο → InputOperation ι (Fin count)) :
    Program R ι ο where
  constantCount := count
  constants := constants
  workspace := 0
  code := tabulateSchedule Finset.univ.toList Sum.inl rows

/-- The coordinatewise addition used in the recombination and transform steps. -/
noncomputable def pointwiseAddProgram (R : Type u) (ι : Type v) [Fintype ι] :
    Program R (Bool × ι) ι :=
  tabulateProgram 0 Fin.elim0 (fun i => .add (false, i) (true, i))

/-- The coordinatewise subtraction used in the two-call and transform steps. -/
noncomputable def pointwiseSubtractProgram (R : Type u) (ι : Type v) [Fintype ι] :
    Program R (Bool × ι) ι :=
  tabulateProgram 0 Fin.elim0 (fun i => .subtract (false, i) (true, i))

/-- The coordinatewise multiplication used in nonrecursive bilinear
maps and after the forward Hadamard transforms. -/
noncomputable def pointwiseMultiplyProgram (R : Type u) (ι : Type v) [Fintype ι] :
    Program R (Bool × ι) ι :=
  tabulateProgram 0 Fin.elim0 (fun i => .multiply (false, i) (true, i))

namespace Statements

/-- Emitting a row performs exactly its stated ring operation and
updates only the selected destination, for any prior writable state. -/
abbrev InputOperationStep {R : Type u} [CommRing R]
    {ι : Type v} {χ : Type z} {σ : Type w} [DecidableEq ι] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (state : (ι ⊕ σ) → R) (row : InputOperation ι χ) (d : σ),
    Instruction.step constants state (row.emit d) =
      Function.update state (.inr d) (row.eval constants (fun i => state (.inl i)))

/-- Emission preserves both arithmetic counts. -/
abbrev InputOperationCounts {ι : Type v} {χ : Type z} {σ : Type w} : Prop :=
  ∀ (row : InputOperation ι χ) (d : σ),
    (row.emit d).cost = row.cost ∧ (row.emit d).variableProducts = row.variableProducts

/-- Every arithmetic row costs at most one operation. -/
abbrev InputOperationCostBound {ι : Type v} {χ : Type z} : Prop :=
  ∀ row : InputOperation ι χ, row.cost ≤ 1

/-- Correctness of a tabulated schedule on each row. Destination
injectivity prevents one row from overwriting another row's output.
Repeated keys, if any, recompute the same value and do not affect this identity. -/
abbrev TabulatedExecution {R : Type u} [CommRing R]
    {ι : Type v} {χ : Type z} {β : Type t} {σ : Type w}
    [DecidableEq ι] [DecidableEq β] [DecidableEq σ] : Prop :=
  ∀ (constants : χ → R) (keys : List β) (destination : β → σ)
    (rows : β → InputOperation ι χ), Function.Injective destination →
    ∀ (state : (ι ⊕ σ) → R) (i : β),
      Schedule.execute constants (tabulateSchedule keys destination rows) state (.inr (destination i)) =
        if i ∈ keys then (rows i).eval constants (fun j => state (.inl j))
        else state (.inr (destination i))

/-- Schedule counts are the sums of their individual row counts. -/
abbrev TabulatedCounts {ι : Type v} {χ : Type z} {β : Type t} {σ : Type w} : Prop :=
  ∀ (keys : List β) (destination : β → σ) (rows : β → InputOperation ι χ),
    Schedule.cost (tabulateSchedule keys destination rows) =
      (keys.map fun i => (rows i).cost).sum ∧
    Schedule.variableProducts (tabulateSchedule keys destination rows) =
      (keys.map fun i => (rows i).variableProducts).sum

/-- Execution of a safely placed elementary array, with operands read
from arbitrary parent input or temporary locations. -/
abbrev PlacedArrayExecution {R : Type u} [CommRing R]
    {ι : Type v} {χ : Type z} {β : Type t} {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}
    [DecidableEq ι] [DecidableEq β] [DecidableEq ι'] [DecidableEq σ'] : Prop :=
  ∀ (inputs : ι → ι' ⊕ σ') (work : β → σ') (coefficients : χ → χ'),
    SafePlacement inputs work → ∀ (constants : χ' → R) (keys : List β)
      (rows : β → InputOperation ι χ) (state : (ι' ⊕ σ') → R) (i : β),
      Schedule.execute constants (placedArray inputs work coefficients keys rows) state (.inr (work i)) =
        if i ∈ keys then (rows i).eval (constants ∘ coefficients) (fun j => state (inputs j))
        else state (.inr (work i))

/-- A placed array preserves every register outside its output locations. -/
abbrev PlacedArrayOutside {R : Type u} [CommRing R]
    {ι : Type v} {χ : Type z} {β : Type t} {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}
    [DecidableEq ι'] [DecidableEq σ'] : Prop :=
  ∀ (inputs : ι → ι' ⊕ σ') (work : β → σ') (coefficients : χ → χ')
    (constants : χ' → R) (keys : List β) (rows : β → InputOperation ι χ)
    (state : (ι' ⊕ σ') → R) (r : ι' ⊕ σ'),
    (∀ i : β, r ≠ .inr (work i)) →
      Schedule.execute constants (placedArray inputs work coefficients keys rows) state r = state r

/-- Exact arithmetic counts of a placed elementary array. -/
abbrev PlacedArrayCounts {ι : Type v} {χ : Type z} {β : Type t}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'} : Prop :=
  ∀ (inputs : ι → ι' ⊕ σ') (work : β → σ') (coefficients : χ → χ')
    (keys : List β) (rows : β → InputOperation ι χ),
    Schedule.cost (placedArray inputs work coefficients keys rows) =
      (keys.map fun i => (rows i).cost).sum ∧
    Schedule.variableProducts (placedArray inputs work coefficients keys rows) =
      (keys.map fun i => (rows i).variableProducts).sum

/-- The complete generated program computes exactly its row specification. -/
abbrev TabulateProgramCorrect {R : Type u} [CommRing R]
    {ι : Type v} {ο : Type w} [DecidableEq ι] [DecidableEq ο] [Fintype ο] : Prop :=
  ∀ (count : ℕ) (constants : Fin count → R) (rows : ο → InputOperation ι (Fin count)),
    (tabulateProgram count constants rows).Computes (fun input o => (rows o).eval constants input)

/-- Exact arithmetic counts and auxiliary storage of a generated
array program. The latter includes its entire shared coefficient pool. -/
abbrev TabulateProgramCounts {R : Type u} {ι : Type v} {ο : Type w} [Fintype ο] : Prop :=
  ∀ (count : ℕ) (constants : Fin count → R) (rows : ο → InputOperation ι (Fin count)),
    (tabulateProgram count constants rows).cost = ∑ o : ο, (rows o).cost ∧
    (tabulateProgram count constants rows).variableProducts = ∑ o : ο, (rows o).variableProducts ∧
    (tabulateProgram count constants rows).auxiliaryStorage = count

/-- Variable products in the tabulated program are separated when
their first selected operand belongs to the first input and their second
selected operand belongs to the second input. Fixed scaling is unrestricted. -/
abbrev TabulateProgramSeparated {R : Type u} [CommRing R]
    {ι : Type v} {ο : Type w} [DecidableEq ι] [DecidableEq ο] [Fintype ο] : Prop :=
  ∀ (count : ℕ) (constants : Fin count → R) (rows : ο → InputOperation (Bool × ι) (Fin count)),
    (∀ (o : ο) (a b : Bool × ι), rows o = .multiply a b → a.1 = false ∧ b.1 = true) →
    (tabulateProgram count constants rows).SeparatedProducts

/-- Verified addition, subtraction, and coordinatewise product programs:
correct values, separated variable products, one ring operation per
coordinate, and no additional coefficient storage. -/
abbrev PointwisePrograms {R : Type u} [CommRing R]
    {ι : Type v} [DecidableEq ι] [Fintype ι] : Prop :=
  (pointwiseAddProgram R ι).Computes (fun input i => input (false, i) + input (true, i)) ∧
  (pointwiseSubtractProgram R ι).Computes (fun input i => input (false, i) - input (true, i)) ∧
  (pointwiseMultiplyProgram R ι).Computes (fun input i => input (false, i) * input (true, i)) ∧
  (pointwiseAddProgram R ι).SeparatedProducts ∧
  (pointwiseSubtractProgram R ι).SeparatedProducts ∧
  (pointwiseMultiplyProgram R ι).SeparatedProducts ∧
  (pointwiseAddProgram R ι).cost = Fintype.card ι ∧
  (pointwiseSubtractProgram R ι).cost = Fintype.card ι ∧
  (pointwiseMultiplyProgram R ι).cost = Fintype.card ι ∧
  (pointwiseAddProgram R ι).auxiliaryStorage = 0 ∧
  (pointwiseSubtractProgram R ι).auxiliaryStorage = 0 ∧
  (pointwiseMultiplyProgram R ι).auxiliaryStorage = 0

end Statements
end MachineProofs.Arithmetic
