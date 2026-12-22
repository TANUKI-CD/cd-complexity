module

public import specs.Arithmetic.EfficientMatrices
public import specs.«2609.11588».NonrecursiveProgram

/-!
# The nonrecursive map with the source's sharp arithmetic counts

Source: `sources/2609.11588/main.tex`, equation `eq:nonrecursive-map`
and "The nonrecursive map over R" in the proof of Theorem
`thm:arithmetic`. The vector index has `m` elements and an operand
is `(u,γ,s)` with `2m+1` coordinates. In the tower application it
is the set of nonunit lower coordinates, of size `2^(j-1)-1`.

Six separate product arrays give `6m` products. Vector differences
cost `2m` subtractions, their first component is scaled at cost `m`,
and two weighted contractions plus one subtraction cost `2m-1`
additions/subtractions and `2m` fixed products. All are actual finite
instructions. The contraction subroutine has its own initialized frame
and shared pool; these are included in auxiliary storage.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

/-- The source's free split coordinates `(u,γ,s)`; the output
uses the same positions for `(F,λ,G)`. -/
abbrev SharpBIndex (κ : Type v) := κ ⊕ (Unit ⊕ κ)

/-- The six source coordinate-product families, each of length `m`. -/
abbrev SharpBTerm (κ : Type v) := Fin 6 × κ

/-- First-input coordinates of the six products:
`s_i,γ,u_i,γ,s_i,u_i`. -/
def sharpBLeft (t : SharpBTerm κ) : SharpBIndex κ :=
  match t.1.val with
  | 0 | 4 => .inr (.inr t.2)
  | 1 | 3 => .inr (.inl ())
  | _ => .inl t.2

/-- Second-input coordinates: `δ,t_i,δ,v_i,v_i,t_i`. -/
def sharpBRight (t : SharpBTerm κ) : SharpBIndex κ :=
  match t.1.val with
  | 0 | 2 => .inr (.inl ())
  | 1 | 5 => .inr (.inr t.2)
  | _ => .inl t.2

/-- The first and second vector differences use product pairs
`(0,1)` and `(2,3)`, respectively. -/
def sharpBDifferenceLeft (j : Bool × κ) : SharpBTerm κ := (if j.1 then 2 else 0, j.2)

/-- The corresponding second product in each vector difference. -/
def sharpBDifferenceRight (j : Bool × κ) : SharpBTerm κ := (if j.1 then 3 else 1, j.2)

/-- The contractions read product family `4` or `5`. -/
def sharpDotRead (side : Bool) (i : κ) : SharpBTerm κ := (if side then 5 else 4, i)

/-- Two fixed weighted contractions. Each row copies its first
term and adds the rest, attaining `2(m-1)` additions overall. -/
noncomputable def sharpDotProgram [Fintype κ] [DecidableEq κ] (pivot : κ) (weights : κ → R) :
    Program R (SharpBTerm κ) Bool :=
  efficientMatrixProgram pivot sharpDotRead (fun _ => weights)

/-- The contraction child's two outputs and its entire workspace. -/
abbrev SharpBChildRegisters (p : Program R (SharpBTerm κ) Bool) := Bool ⊕ Fin p.workspace

/-- Its fixed coefficient pool with the shared call-initialization zero. -/
abbrev SharpBChildPool (p : Program R (SharpBTerm κ) Bool) := Option (Fin p.constantCount)

/-- Raw products, two vector-difference arrays, scaled first
vector, scalar result, and the contraction child's entire call frame. -/
abbrev SharpBRegisters (p : Program R (SharpBTerm κ) Bool) :=
  SharpBTerm κ ⊕ ((Bool × κ) ⊕ (κ ⊕ (Unit ⊕ SharpBChildRegisters p)))

/-- The fixed parameter `μ` and the child's shared extended pool. -/
abbrev SharpBPool (p : Program R (SharpBTerm κ) Bool) := Unit ⊕ SharpBChildPool p

/-- Raw product storage, disjoint from every linear stage. -/
def sharpBProductFrame (p : Program R (SharpBTerm κ) Bool) (t : SharpBTerm κ) : SharpBRegisters p := .inl t

/-- The two vector differences have their own storage. -/
def sharpBDifferenceFrame (p : Program R (SharpBTerm κ) Bool) (j : Bool × κ) : SharpBRegisters p := .inr (.inl j)

/-- The scaled first vector, disjoint from its unscaled input. -/
def sharpBScaledFrame (p : Program R (SharpBTerm κ) Bool) (i : κ) : SharpBRegisters p := .inr (.inr (.inl i))

/-- The scalar difference of the two contraction results. -/
def sharpBScalarFrame (p : Program R (SharpBTerm κ) Bool) : SharpBRegisters p := .inr (.inr (.inr (.inl ())))

/-- The complete initialized child call frame, including outputs. -/
def sharpBDotFrame (p : Program R (SharpBTerm κ) Bool) (r : SharpBChildRegisters p) : SharpBRegisters p :=
  .inr (.inr (.inr (.inr r)))

/-- Constants are fixed before either operand is supplied. -/
def sharpBConstants (p : Program R (SharpBTerm κ) Bool) (μ : R) : SharpBPool p → R :=
  Sum.elim (fun _ => μ) p.callConstants

/-- Original separate input ports for each product. -/
def sharpBProductInputs (p : Program R (SharpBTerm κ) Bool) (j : Bool × SharpBTerm κ) :
    (Bool × SharpBIndex κ) ⊕ SharpBRegisters p :=
  .inl (if j.1 then (true, sharpBRight j.2) else (false, sharpBLeft j.2))

/-- The vector stage reads the completed raw-product array. -/
def sharpBDifferenceInputs (p : Program R (SharpBTerm κ) Bool) (t : SharpBTerm κ) :
    (Bool × SharpBIndex κ) ⊕ SharpBRegisters p := .inr (sharpBProductFrame p t)

/-- Scaling reads the unscaled first vector. -/
def sharpBScaleInputs (p : Program R (SharpBTerm κ) Bool) (i : κ) :
    (Bool × SharpBIndex κ) ⊕ SharpBRegisters p := .inr (sharpBDifferenceFrame p (false, i))

/-- Compute the six product families once from original inputs. -/
noncomputable def sharpBProducts [Fintype κ] (p : Program R (SharpBTerm κ) Bool) :
    Schedule (Bool × SharpBIndex κ) (SharpBRegisters p) (SharpBPool p) :=
  placedArray (sharpBProductInputs p) (sharpBProductFrame p) id Finset.univ.toList
    (fun t => (InputOperation.multiply (false, t) (true, t) : InputOperation (Bool × SharpBTerm κ) (SharpBPool p)))

/-- Form `sδ-γt` and `uδ-γv` in separate vector cells. -/
noncomputable def sharpBDifferences [Fintype κ] (p : Program R (SharpBTerm κ) Bool) :
    Schedule (Bool × SharpBIndex κ) (SharpBRegisters p) (SharpBPool p) :=
  placedArray (sharpBDifferenceInputs p) (sharpBDifferenceFrame p) id Finset.univ.toList
    (fun j => (InputOperation.subtract (sharpBDifferenceLeft j) (sharpBDifferenceRight j) :
      InputOperation (SharpBTerm κ) (SharpBPool p)))

/-- Multiply the first vector by the fixed current parameter. -/
noncomputable def sharpBScale [Fintype κ] (p : Program R (SharpBTerm κ) Bool) :
    Schedule (Bool × SharpBIndex κ) (SharpBRegisters p) (SharpBPool p) :=
  placedArray (sharpBScaleInputs p) (sharpBScaledFrame p) id Finset.univ.toList
    (fun i => (InputOperation.scale (.inl ()) i : InputOperation κ (SharpBPool p)))

/-- The initialized contraction call, sharing its pool once. -/
noncomputable def sharpBDotCall (p : Program R (SharpBTerm κ) Bool) :
    Schedule (Bool × SharpBIndex κ) (SharpBRegisters p) (SharpBPool p) :=
  p.placedCall (sharpBDifferenceInputs p) (sharpBDotFrame p) Sum.inr

/-- One final subtraction forms `λ`. -/
def sharpBScalarSubtract (p : Program R (SharpBTerm κ) Bool) :
    Schedule (Bool × SharpBIndex κ) (SharpBRegisters p) (SharpBPool p) :=
  [.subtract (sharpBScalarFrame p) (.inr (sharpBDotFrame p (.inl false))) (.inr (sharpBDotFrame p (.inl true)))]

/-- All stages in actual execution order. -/
noncomputable def sharpBSchedule [Fintype κ] (p : Program R (SharpBTerm κ) Bool) :
    Schedule (Bool × SharpBIndex κ) (SharpBRegisters p) (SharpBPool p) :=
  sharpBProducts p ++ sharpBDifferences p ++ sharpBScale p ++ sharpBDotCall p ++ sharpBScalarSubtract p

/-- Read the completed `(F,λ,G)` values for the final free copies. -/
def sharpBOutputs (p : Program R (SharpBTerm κ) Bool) :
    SharpBIndex κ → (Bool × SharpBIndex κ) ⊕ SharpBRegisters p :=
  Sum.elim (fun i => .inr (sharpBScaledFrame p i))
    (Sum.elim (fun _ => .inr (sharpBScalarFrame p)) (fun i => .inr (sharpBDifferenceFrame p (true, i))))

/-- Equation `eq:nonrecursive-map` on the split coordinates,
with each product written first-input times second-input. -/
def sharpBValue [Fintype κ] (μ : R) (weights : κ → R) (x y : SharpBIndex κ → R) : SharpBIndex κ → R :=
  Sum.elim (fun i => μ * (x (.inr (.inr i)) * y (.inr (.inl ())) - x (.inr (.inl ())) * y (.inr (.inr i))))
    (Sum.elim (fun _ => (∑ i, weights i * (x (.inr (.inr i)) * y (.inl i))) -
      ∑ i, weights i * (x (.inl i) * y (.inr (.inr i))))
      (fun i => x (.inl i) * y (.inr (.inl ())) - x (.inr (.inl ())) * y (.inl i)))

/-- The complete sharp base-ring evaluator, including the actual
weighted-contraction program and all its fixed data and workspace. -/
noncomputable def sharpBProgram [Fintype κ] [DecidableEq κ] (pivot : κ) (μ : R) (weights : κ → R) :
    Program R (Bool × SharpBIndex κ) (SharpBIndex κ) :=
  let p := sharpDotProgram pivot weights
  assembleProgram (Fintype.equivFin (SharpBRegisters p)) (Fintype.equivFin (SharpBPool p))
    (sharpBConstants p μ) (sharpBSchedule p) (sharpBOutputs p)

namespace Statements

/-- The two contractions and their actual arithmetic and layout.
The output frame is separate from the reused matrix term buffer. -/
abbrev SharpDotProgramCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (pivot : κ) (weights : κ → R),
  (sharpDotProgram pivot weights).Computes (fun input side => ∑ i, weights i * input (sharpDotRead side i)) ∧
  (sharpDotProgram pivot weights).variableProducts = 0 ∧
  (sharpDotProgram pivot weights).additions = 2 * (Fintype.card κ - 1) ∧
  (sharpDotProgram pivot weights).fixedScalarProducts = 2 * Fintype.card κ ∧
  (sharpDotProgram pivot weights).constantCount = 2 * Fintype.card κ + 1 ∧
  (sharpDotProgram pivot weights).workspace = Fintype.card κ + 2

/-- All four placed phases have injective writable frames and
read ports disjoint from those frames. -/
abbrev SharpBPlacements : Prop := ∀ p : Program R (SharpBTerm κ) Bool,
  SafePlacement (sharpBProductInputs p) (sharpBProductFrame p) ∧
  SafePlacement (sharpBDifferenceInputs p) (sharpBDifferenceFrame p) ∧
  SafePlacement (sharpBScaleInputs p) (sharpBScaledFrame p) ∧
  SafePlacement (sharpBDifferenceInputs p) (sharpBDotFrame p)

/-- Actual values of the raw products, for arbitrary old registers. -/
abbrev SharpBProductsCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (p : Program R (SharpBTerm κ) Bool) (constants : SharpBPool p → R)
    (state : (Bool × SharpBIndex κ) ⊕ SharpBRegisters p → R) (t : SharpBTerm κ),
    Schedule.execute constants (sharpBProducts p) state (.inr (sharpBProductFrame p t)) =
      state (.inl (false, sharpBLeft t)) * state (.inl (true, sharpBRight t))

/-- Actual values of the two vector differences. -/
abbrev SharpBDifferencesCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (p : Program R (SharpBTerm κ) Bool) (constants : SharpBPool p → R)
    (state : (Bool × SharpBIndex κ) ⊕ SharpBRegisters p → R) (j : Bool × κ),
    Schedule.execute constants (sharpBDifferences p) state (.inr (sharpBDifferenceFrame p j)) =
      state (.inr (sharpBProductFrame p (sharpBDifferenceLeft j))) -
      state (.inr (sharpBProductFrame p (sharpBDifferenceRight j)))

/-- Actual value after fixed scaling of the first vector. -/
abbrev SharpBScaleCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (p : Program R (SharpBTerm κ) Bool) (constants : SharpBPool p → R)
    (state : (Bool × SharpBIndex κ) ⊕ SharpBRegisters p → R) (i : κ),
    Schedule.execute constants (sharpBScale p) state (.inr (sharpBScaledFrame p i)) =
      constants (.inl ()) * state (.inr (sharpBDifferenceFrame p (false, i)))

/-- The initialized child computes its actual `run` on raw products. -/
abbrev SharpBDotCallCorrect [DecidableEq κ] : Prop :=
  ∀ (p : Program R (SharpBTerm κ) Bool) (μ : R)
    (state : (Bool × SharpBIndex κ) ⊕ SharpBRegisters p → R) (side : Bool),
    Schedule.execute (sharpBConstants p μ) (sharpBDotCall p) state (.inr (sharpBDotFrame p (.inl side))) =
      p.run (fun t => state (.inr (sharpBProductFrame p t))) side

/-- Exact separate counts of the three array phases, which contain
all variable products and the vector reconstruction work. -/
abbrev SharpBArrayCounts [Fintype κ] : Prop := ∀ p : Program R (SharpBTerm κ) Bool,
  (sharpBProducts p).variableProducts = 6 * Fintype.card κ ∧
  (sharpBProducts p).additions = 0 ∧ (sharpBProducts p).fixedScalarProducts = 0 ∧
  (sharpBDifferences p).variableProducts = 0 ∧
  (sharpBDifferences p).additions = 2 * Fintype.card κ ∧ (sharpBDifferences p).fixedScalarProducts = 0 ∧
  (sharpBScale p).variableProducts = 0 ∧
  (sharpBScale p).additions = 0 ∧ (sharpBScale p).fixedScalarProducts = Fintype.card κ

/-- Exact source counts after all stages, including the initialized
contraction call and its final scalar subtraction. -/
abbrev SharpBScheduleCounts [Fintype κ] [DecidableEq κ] : Prop := ∀ (pivot : κ) (weights : κ → R),
  (sharpBSchedule (sharpDotProgram pivot weights)).variableProducts = 6 * Fintype.card κ ∧
  (sharpBSchedule (sharpDotProgram pivot weights)).additions = 4 * Fintype.card κ - 1 ∧
  (sharpBSchedule (sharpDotProgram pivot weights)).fixedScalarProducts = 3 * Fintype.card κ ∧
  (sharpBSchedule (sharpDotProgram pivot weights)).cost = 13 * Fintype.card κ - 1

/-- All three output components agree with the source formula,
from arbitrary old values in every writable phase and child frame. -/
abbrev SharpBScheduleCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (μ : R) (weights : κ → R)
    (state : (Bool × SharpBIndex κ) ⊕ SharpBRegisters (sharpDotProgram pivot weights) → R) (o : SharpBIndex κ),
    Schedule.execute (sharpBConstants (sharpDotProgram pivot weights) μ)
      (sharpBSchedule (sharpDotProgram pivot weights)) state (sharpBOutputs (sharpDotProgram pivot weights) o) =
      sharpBValue μ weights (fun i => state (.inl (false, i))) (fun i => state (.inl (true, i))) o

/-- Multiplications in the actual schedule are separate linear
coordinate forms in the two original operands. -/
abbrev SharpBScheduleSeparated [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (p : Program R (SharpBTerm κ) Bool), p.variableProducts = 0 → ∀ μ : R,
    Schedule.SeparatedProducts (sharpBConstants p μ) (sharpBSchedule p)

/-- The compiled evaluator computes the actual split map. -/
abbrev SharpBProgramCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (pivot : κ) (μ : R) (weights : κ → R),
  (sharpBProgram pivot μ weights).Computes (fun input => sharpBValue μ weights
    (fun i => input (false, i)) (fun i => input (true, i)))

/-- The source's exact `(6m,4m-1,3m)` arithmetic counts and linear
auxiliary storage, including the entire initialized contraction child. -/
abbrev SharpBProgramCounts [Fintype κ] [DecidableEq κ] : Prop := ∀ (pivot : κ) (μ : R) (weights : κ → R),
  (sharpBProgram pivot μ weights).variableProducts = 6 * Fintype.card κ ∧
  (sharpBProgram pivot μ weights).additions = 4 * Fintype.card κ - 1 ∧
  (sharpBProgram pivot μ weights).fixedScalarProducts = 3 * Fintype.card κ ∧
  (sharpBProgram pivot μ weights).cost = 13 * Fintype.card κ - 1 ∧
  (sharpBProgram pivot μ weights).auxiliaryStorage = 12 * Fintype.card κ + 8

/-- The compiled sharp evaluator retains separated products. -/
abbrev SharpBProgramSeparated [Fintype κ] [DecidableEq κ] : Prop := ∀ (pivot : κ) (μ : R) (weights : κ → R),
  (sharpBProgram pivot μ weights).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson
