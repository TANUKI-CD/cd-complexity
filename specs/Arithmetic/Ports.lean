module

public import specs.Arithmetic.BatchedCalls

/-!
# Free fixed selection of program input and output coordinates

Source: `sources/2609.11588/main.tex`, the standard-coordinate
convention of Algorithm `alg:multiplication`, equations
`eq:imaginary-splitting` and `eq:general-fusion`, and Proposition
`prop:workspace`. Coordinate selection and copies add no arithmetic.
The wrapper below executes a complete initialized actual child,
then copies the selected outputs. Its full child frame and shared
pool are counted. Selection may repeat coordinates.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w a b
variable {R : Type u} {ι : Type v} {ο : Type w} {ι' : Type a} {ο' : Type b}

/-- Fixed selection preserves the two original operand-side labels. -/
def selectedInputs (p : Program R (Bool × ι) ο) (read : ι → ι') (j : Bool × ι) :
    (Bool × ι') ⊕ (ο ⊕ Fin p.workspace) := .inl (j.1, read j.2)

/-- Actual program with fixed input selection and output copies.
The original program's instructions and pool are included once. -/
noncomputable def selectProgram [CommRing R] [Fintype ο] [Fintype ο'] (p : Program R (Bool × ι) ο)
    (read : ι → ι') (outputs : ο' → ο) : Program R (Bool × ι') ο' :=
  assembleProgram (Fintype.equivFin (ο ⊕ Fin p.workspace)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (p.placedCall (selectedInputs p read) id id) (fun o => .inr (.inl (outputs o)))

namespace Statements

/-- Complete child frame is disjoint from its selected read-only ports. -/
abbrev SelectedPlacement : Prop := ∀ (p : Program R (Bool × ι) ο) (read : ι → ι'),
  SafePlacement (selectedInputs p read) (id : (ο ⊕ Fin p.workspace) → (ο ⊕ Fin p.workspace))

/-- Actual execution with coordinate selection, not an assumed
reindexing oracle or a change to the arithmetic interpreter. -/
abbrev SelectProgramCorrect [CommRing R] [Fintype ο] [Fintype ο']
    [DecidableEq ι] [DecidableEq ι'] [DecidableEq ο] [DecidableEq ο'] : Prop :=
  ∀ (p : Program R (Bool × ι) ο) (read : ι → ι') (outputs : ο' → ο),
    (selectProgram p read outputs).Computes (fun input o => p.run (fun j => input (j.1, read j.2)) (outputs o))

/-- Exact total and separate arithmetic counts and complete
storage. Initialization and coordinate copies are free arithmetic. -/
abbrev SelectProgramCounts [CommRing R] [Fintype ο] [Fintype ο'] : Prop :=
  ∀ (p : Program R (Bool × ι) ο) (read : ι → ι') (outputs : ο' → ο),
    (selectProgram p read outputs).cost = p.cost ∧
    (selectProgram p read outputs).variableProducts = p.variableProducts ∧
    (selectProgram p read outputs).additions = p.additions ∧
    (selectProgram p read outputs).fixedScalarProducts = p.fixedScalarProducts ∧
    (selectProgram p read outputs).auxiliaryStorage = p.auxiliaryStorage + Fintype.card ο + 1

/-- Separate coordinate selections preserve the child's actual
prefix separation, including repeated input and output coordinates. -/
abbrev SelectProgramSeparated [CommRing R] [Fintype ο] [Fintype ο']
    [DecidableEq ι] [DecidableEq ι'] [DecidableEq ο] [DecidableEq ο'] : Prop :=
  ∀ (p : Program R (Bool × ι) ο), p.SeparatedProducts → ∀ (read : ι → ι') (outputs : ο' → ο),
    (selectProgram p read outputs).SeparatedProducts

end Statements
end MachineProofs.Arithmetic
