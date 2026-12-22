module

public import specs.Arithmetic.Counts
public import specs.Arithmetic.Reduction

/-!
# Exact linear-arithmetic counts through the array compiler

Source: `sources/2609.11588/main.tex`, the input forms and output
reconstruction in the proof of Theorem `thm:arithmetic`. The separate
`A,E` counts must hold for actual emitted and compiled instructions.
These statements extend the existing total/product counting rules to
array rows, accumulation, and finite-frame compilation.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w z t v' w' z'

/-- The addition/subtraction count of one elementary array row. -/
def InputOperation.additions {ι : Type v} {χ : Type z} : InputOperation ι χ → ℕ
  | .add _ _ | .subtract _ _ => 1
  | _ => 0

/-- The fixed-scalar product count of one elementary array row. -/
def InputOperation.fixedScalarProducts {ι : Type v} {χ : Type z} : InputOperation ι χ → ℕ
  | .scale _ _ => 1
  | _ => 0

namespace Statements

/-- Emission preserves the source's separate linear counters. -/
abbrev InputOperationLinearCounts {ι : Type v} {χ : Type z} {σ : Type w} : Prop :=
  ∀ (row : InputOperation ι χ) (d : σ),
    (row.emit d).additions = row.additions ∧
    (row.emit d).fixedScalarProducts = row.fixedScalarProducts

/-- An emitted array schedule has the sum of its row counts. -/
abbrev TabulatedLinearCounts {ι : Type v} {χ : Type z} {κ : Type t} {σ : Type w} : Prop :=
  ∀ (keys : List κ) (destination : κ → σ) (rows : κ → InputOperation ι χ),
    (tabulateSchedule keys destination rows).additions = (keys.map (fun k => (rows k).additions)).sum ∧
    (tabulateSchedule keys destination rows).fixedScalarProducts =
      (keys.map (fun k => (rows k).fixedScalarProducts)).sum

/-- Array placement adds neither additions nor fixed products. -/
abbrev PlacedArrayLinearCounts {ι : Type v} {χ : Type z} {κ : Type t}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'} : Prop :=
  ∀ (inputs : ι → ι' ⊕ σ') (work : κ → σ') (coefficients : χ → χ')
    (keys : List κ) (rows : κ → InputOperation ι χ),
    (placedArray inputs work coefficients keys rows).additions = (keys.map (fun k => (rows k).additions)).sum ∧
    (placedArray inputs work coefficients keys rows).fixedScalarProducts =
      (keys.map (fun k => (rows k).fixedScalarProducts)).sum

/-- A complete tabulated program has the exact row-wise `A,E`
counts, including the compiler's designated output placement. -/
abbrev TabulateProgramLinearCounts {R : Type u} {ι : Type v} {ο : Type w} [Fintype ο] : Prop :=
  ∀ (count : ℕ) (constants : Fin count → R) (rows : ο → InputOperation ι (Fin count)),
    (tabulateProgram count constants rows).additions = ∑ o, (rows o).additions ∧
    (tabulateProgram count constants rows).fixedScalarProducts = ∑ o, (rows o).fixedScalarProducts

/-- Logical-frame compilation and the final result copies preserve
both separate linear counters of the input schedule exactly. -/
abbrev AssembleProgramLinearCounts {R : Type u} {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [Fintype ο] {registerCount constantCount : ℕ} : Prop :=
  ∀ (registers : σ ≃ Fin registerCount) (coefficients : χ ≃ Fin constantCount)
    (constants : χ → R) (code : Schedule ι σ χ) (outputs : ο → ι ⊕ σ),
    (assembleProgram registers coefficients constants code outputs).additions = code.additions ∧
    (assembleProgram registers coefficients constants code outputs).fixedScalarProducts = code.fixedScalarProducts

/-- Accumulating a list uses one addition per term and no fixed
products. The optimized row starts from its first term, so this list
contains exactly the remaining `d-1` terms in the source. -/
abbrev AccumulateLinearCounts {ι : Type v} {σ : Type w} {χ : Type z} {κ : Type t} : Prop :=
  ∀ (keys : List κ) (accumulator : σ) (terms : κ → ι ⊕ σ),
    (accumulate (χ := χ) keys accumulator terms).additions = keys.length ∧
    (accumulate (χ := χ) keys accumulator terms).fixedScalarProducts = 0

end Statements
end MachineProofs.Arithmetic
