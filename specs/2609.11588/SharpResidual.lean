module

public import specs.Arithmetic.EfficientMatrices
public import specs.«2609.11588».ArithmeticBounds

/-!
# Sharp scalar and mixed terms for full multiplication

Source: `sources/2609.11588/main.tex`, equation
`eq:scalar--imaginary`, and "Reconstruction and weights" in the
proof of Theorem `thm:arithmetic`. An operand is `(α,X)` with
`m=card κ` nonunit coordinates and `N=m+1` total coordinates.

This program forms `αβ-⟨X,Y⟩` and `αY+βX`. The alternating
result is supplied by the other root stage and needs a further
`m` additions. The present stage has exactly `3m+1=3N-2`
variable products, `2m` additions/subtractions, and `m` fixed
products. A contraction starts from its first term, so there is
no addition for initializing the sum. All fixed weights and the
initialized contraction frame are included in storage.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

/-- The original scalar coordinate and `m` nonunit coordinates. -/
abbrev SharpResidualIndex (κ : Type v) := Unit ⊕ κ

/-- One scalar product `αβ` and the three length-`m` families
`X_iY_i`, `αY_i`, and `X_iβ`. -/
abbrev SharpResidualTerm (κ : Type v) := Unit ⊕ (Fin 3 × κ)

/-- First-input coordinate of each of the source's products. -/
def sharpResidualLeft : SharpResidualTerm κ → SharpResidualIndex κ :=
  Sum.elim (fun _ => .inl ()) (fun t => if t.1 = 1 then .inl () else .inr t.2)

/-- Second-input coordinate, always belonging to the other operand. -/
def sharpResidualRight : SharpResidualTerm κ → SharpResidualIndex κ :=
  Sum.elim (fun _ => .inl ()) (fun t => if t.1 = 2 then .inl () else .inr t.2)

/-- The actual nonempty weighted contraction of the `X_iY_i`
products, using only fixed scaling and `m-1` additions. -/
noncomputable def sharpResidualDot [Fintype κ] [DecidableEq κ] (pivot : κ) (weights : κ → R) :
    Program R (SharpResidualTerm κ) Unit :=
  efficientMatrixProgram pivot (fun _ i => .inr (0, i)) (fun _ => weights)

/-- Raw products, the contraction child's complete frame, and
the final scalar/mixed values occupy disjoint registers. -/
abbrev SharpResidualRegisters (p : Program R (SharpResidualTerm κ) Unit) :=
  SharpResidualTerm κ ⊕ ((Unit ⊕ Fin p.workspace) ⊕ SharpResidualIndex κ)

/-- Product cells are separate from every reconstruction cell. -/
def sharpResidualProductFrame (p : Program R (SharpResidualTerm κ) Unit) (t : SharpResidualTerm κ) :
    SharpResidualRegisters p := .inl t

/-- Complete initialized weighted-contraction frame. -/
def sharpResidualDotFrame (p : Program R (SharpResidualTerm κ) Unit) (r : Unit ⊕ Fin p.workspace) :
    SharpResidualRegisters p := .inr (.inl r)

/-- Final scalar and mixed-result cells. -/
def sharpResidualFinalFrame (p : Program R (SharpResidualTerm κ) Unit) (o : SharpResidualIndex κ) :
    SharpResidualRegisters p := .inr (.inr o)

/-- The products read the two original operands directly. -/
def sharpResidualProductInputs (p : Program R (SharpResidualTerm κ) Unit) (j : Bool × SharpResidualTerm κ) :
    (Bool × SharpResidualIndex κ) ⊕ SharpResidualRegisters p :=
  .inl (if j.1 then (true, sharpResidualRight j.2) else (false, sharpResidualLeft j.2))

/-- The contraction reads the completed product array. -/
def sharpResidualDotInputs (p : Program R (SharpResidualTerm κ) Unit) (t : SharpResidualTerm κ) :
    (Bool × SharpResidualIndex κ) ⊕ SharpResidualRegisters p := .inr (sharpResidualProductFrame p t)

/-- The scalar result reads `αβ` and the contraction; a mixed
result reads its `αY_i` and `X_iβ` products. -/
def sharpResidualFinalInputs (p : Program R (SharpResidualTerm κ) Unit) (j : Bool × SharpResidualIndex κ) :
    (Bool × SharpResidualIndex κ) ⊕ SharpResidualRegisters p :=
  match j.2 with
  | .inl _ => if j.1 then .inr (sharpResidualDotFrame p (.inl ()))
    else .inr (sharpResidualProductFrame p (.inl ()))
  | .inr i => .inr (sharpResidualProductFrame p (.inr (if j.1 then 2 else 1, i)))

/-- Scalar subtraction or mixed addition, one per output cell. -/
def sharpResidualFinalRow (p : Program R (SharpResidualTerm κ) Unit) (o : SharpResidualIndex κ) :
    InputOperation (Bool × SharpResidualIndex κ) (Option (Fin p.constantCount)) :=
  match o with
  | .inl _ => .subtract (false, o) (true, o)
  | .inr _ => .add (false, o) (true, o)

/-- Exactly one instruction per source variable product. -/
noncomputable def sharpResidualProducts [Fintype κ] (p : Program R (SharpResidualTerm κ) Unit) :
    Schedule (Bool × SharpResidualIndex κ) (SharpResidualRegisters p) (Option (Fin p.constantCount)) :=
  placedArray (sharpResidualProductInputs p) (sharpResidualProductFrame p) id Finset.univ.toList
    (fun t => (InputOperation.multiply (false, t) (true, t) :
      InputOperation (Bool × SharpResidualTerm κ) (Option (Fin p.constantCount))))

/-- Execute the complete weighted-contraction program with reset. -/
noncomputable def sharpResidualDotCall (p : Program R (SharpResidualTerm κ) Unit) :
    Schedule (Bool × SharpResidualIndex κ) (SharpResidualRegisters p) (Option (Fin p.constantCount)) :=
  p.placedCall (sharpResidualDotInputs p) (sharpResidualDotFrame p) id

/-- The scalar subtraction and `m` mixed additions. -/
noncomputable def sharpResidualFinal [Fintype κ] (p : Program R (SharpResidualTerm κ) Unit) :
    Schedule (Bool × SharpResidualIndex κ) (SharpResidualRegisters p) (Option (Fin p.constantCount)) :=
  placedArray (sharpResidualFinalInputs p) (sharpResidualFinalFrame p) id Finset.univ.toList (sharpResidualFinalRow p)

/-- All scalar/mixed work in actual execution order. -/
noncomputable def sharpResidualSchedule [Fintype κ] (p : Program R (SharpResidualTerm κ) Unit) :
    Schedule (Bool × SharpResidualIndex κ) (SharpResidualRegisters p) (Option (Fin p.constantCount)) :=
  sharpResidualProducts p ++ sharpResidualDotCall p ++ sharpResidualFinal p

/-- The source's scalar and mixed terms, before adding the
alternating product to the mixed vector. -/
def sharpResidualValue [Fintype κ] (weights : κ → R) (x y : SharpResidualIndex κ → R) : SharpResidualIndex κ → R :=
  Sum.elim (fun _ => x (.inl ()) * y (.inl ()) - ∑ i, weights i * (x (.inr i) * y (.inr i)))
    (fun i => x (.inl ()) * y (.inr i) + x (.inr i) * y (.inl ()))

/-- The complete actual program for the source's sharp scalar
and mixed work, including its initialized weighted-dot child. -/
noncomputable def sharpResidualProgram [Fintype κ] [DecidableEq κ] (pivot : κ) (weights : κ → R) :
    Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ) :=
  let p := sharpResidualDot pivot weights
  assembleProgram (Fintype.equivFin (SharpResidualRegisters p)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (sharpResidualSchedule p) (fun o => .inr (sharpResidualFinalFrame p o))

namespace Statements

/-- Correct actual contraction and its exact linear counts,
including the matrix pool and its reused term buffer. -/
abbrev SharpResidualDotCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (pivot : κ) (weights : κ → R),
  (sharpResidualDot pivot weights).Computes (fun input _ => ∑ i, weights i * input (.inr (0, i))) ∧
  (sharpResidualDot pivot weights).variableProducts = 0 ∧
  (sharpResidualDot pivot weights).additions = Fintype.card κ - 1 ∧
  (sharpResidualDot pivot weights).fixedScalarProducts = Fintype.card κ ∧
  (sharpResidualDot pivot weights).constantCount = Fintype.card κ + 1 ∧
  (sharpResidualDot pivot weights).workspace = Fintype.card κ + 1

/-- The three phases have disjoint read and write locations. -/
abbrev SharpResidualPlacements : Prop := ∀ p : Program R (SharpResidualTerm κ) Unit,
  SafePlacement (sharpResidualProductInputs p) (sharpResidualProductFrame p) ∧
  SafePlacement (sharpResidualDotInputs p) (sharpResidualDotFrame p) ∧
  SafePlacement (sharpResidualFinalInputs p) (sharpResidualFinalFrame p)

/-- Actual raw-product execution for arbitrary old register values. -/
abbrev SharpResidualProductsCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (p : Program R (SharpResidualTerm κ) Unit) (constants : Option (Fin p.constantCount) → R)
    (state : (Bool × SharpResidualIndex κ) ⊕ SharpResidualRegisters p → R) (t : SharpResidualTerm κ),
    Schedule.execute constants (sharpResidualProducts p) state (.inr (sharpResidualProductFrame p t)) =
      state (.inl (false, sharpResidualLeft t)) * state (.inl (true, sharpResidualRight t))

/-- Actual last-phase evaluation of each scalar or mixed row,
on any prior values of the product and contraction frames. -/
abbrev SharpResidualFinalCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (p : Program R (SharpResidualTerm κ) Unit) (constants : Option (Fin p.constantCount) → R)
    (state : (Bool × SharpResidualIndex κ) ⊕ SharpResidualRegisters p → R) (o : SharpResidualIndex κ),
    Schedule.execute constants (sharpResidualFinal p) state (.inr (sharpResidualFinalFrame p o)) =
      (sharpResidualFinalRow p o).eval constants (fun j => state (sharpResidualFinalInputs p j))

/-- The two array phases have `(3m+1,0,0)` and `(0,m+1,0)`
counts respectively. The contraction supplies the other `m-1`
additions and all `m` fixed products. -/
abbrev SharpResidualArrayCounts [Fintype κ] : Prop := ∀ p : Program R (SharpResidualTerm κ) Unit,
  (sharpResidualProducts p).variableProducts = 3 * Fintype.card κ + 1 ∧
  (sharpResidualProducts p).additions = 0 ∧ (sharpResidualProducts p).fixedScalarProducts = 0 ∧
  (sharpResidualFinal p).variableProducts = 0 ∧
  (sharpResidualFinal p).additions = Fintype.card κ + 1 ∧ (sharpResidualFinal p).fixedScalarProducts = 0

/-- Every result of the complete actual schedule is the specified
scalar or mixed term, even with arbitrary old writable values. -/
abbrev SharpResidualScheduleCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (weights : κ → R)
    (state : (Bool × SharpResidualIndex κ) ⊕ SharpResidualRegisters (sharpResidualDot pivot weights) → R)
    (o : SharpResidualIndex κ),
    Schedule.execute (sharpResidualDot pivot weights).callConstants (sharpResidualSchedule (sharpResidualDot pivot weights)) state
      (.inr (sharpResidualFinalFrame (sharpResidualDot pivot weights) o)) =
      sharpResidualValue weights (fun i => state (.inl (false, i))) (fun i => state (.inl (true, i))) o

/-- Exact arithmetic of the complete source scalar/mixed stage. -/
abbrev SharpResidualScheduleCounts [Fintype κ] [DecidableEq κ] : Prop := ∀ (pivot : κ) (weights : κ → R),
  (sharpResidualSchedule (sharpResidualDot pivot weights)).variableProducts = 3 * Fintype.card κ + 1 ∧
  (sharpResidualSchedule (sharpResidualDot pivot weights)).additions = 2 * Fintype.card κ ∧
  (sharpResidualSchedule (sharpResidualDot pivot weights)).fixedScalarProducts = Fintype.card κ

/-- Only the first phase contains variable products, each on
separate original coordinates of the two operands. -/
abbrev SharpResidualScheduleSeparated [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ p : Program R (SharpResidualTerm κ) Unit, p.variableProducts = 0 →
    Schedule.SeparatedProducts p.callConstants (sharpResidualSchedule p)

/-- Compilation preserves the actual specified scalar/mixed value. -/
abbrev SharpResidualProgramCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (pivot : κ) (weights : κ → R),
  (sharpResidualProgram pivot weights).Computes (fun input => sharpResidualValue weights
    (fun i => input (false, i)) (fun i => input (true, i)))

/-- Exact source products and linear arithmetic, with every child
frame and fixed coefficient included in the storage `6m+6`. -/
abbrev SharpResidualProgramResources [Fintype κ] [DecidableEq κ] : Prop := ∀ (pivot : κ) (weights : κ → R),
  (sharpResidualProgram pivot weights).SeparatedProducts ∧
  (sharpResidualProgram pivot weights).variableProducts = 3 * Fintype.card κ + 1 ∧
  (sharpResidualProgram pivot weights).additions = 2 * Fintype.card κ ∧
  (sharpResidualProgram pivot weights).fixedScalarProducts = Fintype.card κ ∧
  (sharpResidualProgram pivot weights).cost = 6 * Fintype.card κ + 1 ∧
  (sharpResidualProgram pivot weights).auxiliaryStorage = 6 * Fintype.card κ + 6

end Statements
end MachineProofs.CayleyDickson
