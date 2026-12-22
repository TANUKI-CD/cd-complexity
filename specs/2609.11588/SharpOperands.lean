module

public import specs.«2609.11588».CoefficientArithmetic
public import specs.«2609.11588».SharpNonrecursive

/-!
# Sharing fixed-root products between the two operand signs

Source: `sources/2609.11588/main.tex`, equation `eq:zpm` and
"Work per call" in the proof of Theorem `thm:arithmetic`.
The source forms `ρs` and `ρt` once, then obtains both signs
`u±ρs` and `v±ρt` by four length-`m` coefficient additions.

The fixed multiplications use their precomputed matrices, as
permitted by the paper's fixed-data convention. The matrix
implementation has stronger counts than the paper's table
bound. It uses arbitrary finite generators, without treating
the representation section as a linear map on variable inputs.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

/-- A scaled coefficient is indexed by operand side and vector
coordinate, followed by its base-ring representative coordinate. -/
abbrev SharpOperandScaleIndex (model : CoefficientModel R S) (κ : Type w) := (Bool × κ) × Fin model.dimension

/-- Output signs: `false` means plus and `true` means minus.
The remaining indices are operand side, vector, and coefficient. -/
abbrev SharpOperandOutput (model : CoefficientModel R S) (κ : Type w) := (Bool × (Bool × κ)) × Fin model.dimension

/-- Each matrix row reads the same original `s_i` or `t_i`
representative, independently of the later choice of sign. -/
def sharpOperandScaleRead (model : CoefficientModel R S) (o : SharpOperandScaleIndex model κ) (h : Fin model.dimension) :
    Bool × (SharpBIndex κ × Fin model.dimension) := (o.1.1, (.inr (.inr o.1.2), h))

/-- Fixed columns for multiplication by `ρ`; representations
are chosen only for the fixed elements `ρζ_h`. -/
def sharpOperandScaleMatrix (model : CoefficientModel R S) (ρ : S) (o : SharpOperandScaleIndex model κ)
    (h : Fin model.dimension) : R := model.represent (ρ * model.generator h) o.2

/-- One actual matrix program computes all `2m` fixed products
`ρs_i,ρt_i`, once for both recursive operand signs. -/
noncomputable def sharpOperandScaleProgram [Fintype κ] (model : CoefficientModel R S) (ρ : S) :
    Program R (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpOperandScaleIndex model κ) :=
  efficientMatrixProgram (coefficientPivot model) (sharpOperandScaleRead model) (sharpOperandScaleMatrix model ρ)

/-- The fixed linear map of that actual shared multiplication. -/
noncomputable def sharpOperandScaleMap (model : CoefficientModel R S) (ρ : S) :
    (Bool × (SharpBIndex κ × Fin model.dimension) → R) →ₗ[R] (SharpOperandScaleIndex model κ → R) :=
  efficientMatrixMap (sharpOperandScaleRead model) (sharpOperandScaleMatrix model ρ)

/-- Both signs are fixed linear maps on the original operands,
using the one shared matrix result. -/
noncomputable def sharpOperandMap (model : CoefficientModel R S) (ρ : S) :
    (Bool × (SharpBIndex κ × Fin model.dimension) → R) →ₗ[R] (SharpOperandOutput model κ → R) :=
  LinearMap.pi (fun o => if o.1.1 then
    (LinearMap.proj (o.1.2.1, (.inl o.1.2.2, o.2)) :
      (Bool × (SharpBIndex κ × Fin model.dimension) → R) →ₗ[R] R) -
      (LinearMap.proj (o.1.2, o.2)).comp (sharpOperandScaleMap model ρ)
    else LinearMap.proj (o.1.2.1, (.inl o.1.2.2, o.2)) +
      (LinearMap.proj (o.1.2, o.2)).comp (sharpOperandScaleMap model ρ))

/-- Complete shared-scale frame and separate arrays for all
four prepared operands. Both child outputs and workspace count. -/
abbrev SharpOperandRegisters [Fintype κ] (model : CoefficientModel R S) (ρ : S) :=
  (SharpOperandScaleIndex model κ ⊕ Fin (sharpOperandScaleProgram (κ := κ) model ρ).workspace) ⊕
    SharpOperandOutput model κ

/-- Final rows read the original `u_i,v_i` or the saved `ρs_i,ρt_i`. -/
def sharpOperandFinalInputs [Fintype κ] (model : CoefficientModel R S) (ρ : S)
    (j : Bool × SharpOperandScaleIndex model κ) :
    (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpOperandRegisters (κ := κ) model ρ :=
  if j.1 then .inr (.inl (.inl j.2)) else .inl (j.2.1.1, (.inl j.2.1.2, j.2.2))

/-- Each plus or minus output needs just one coordinate addition
or subtraction after the shared fixed multiplication. -/
def sharpOperandFinalRow [Fintype κ] (model : CoefficientModel R S) (ρ : S) (o : SharpOperandOutput model κ) :
    InputOperation (Bool × SharpOperandScaleIndex model κ) (Option (Fin (sharpOperandScaleProgram (κ := κ) model ρ).constantCount)) :=
  if o.1.1 then .subtract (false, (o.1.2, o.2)) (true, (o.1.2, o.2))
  else .add (false, (o.1.2, o.2)) (true, (o.1.2, o.2))

/-- Initialized actual shared fixed-multiplication call. -/
noncomputable def sharpOperandScaleCall [Fintype κ] (model : CoefficientModel R S) (ρ : S) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpOperandRegisters (κ := κ) model ρ)
      (Option (Fin (sharpOperandScaleProgram (κ := κ) model ρ).constantCount)) :=
  (sharpOperandScaleProgram (κ := κ) model ρ).placedCall Sum.inl Sum.inl id

/-- Four actual length-`m` coefficient additions/subtractions. -/
noncomputable def sharpOperandFinal [Fintype κ] (model : CoefficientModel R S) (ρ : S) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpOperandRegisters (κ := κ) model ρ)
      (Option (Fin (sharpOperandScaleProgram (κ := κ) model ρ).constantCount)) :=
  placedArray (sharpOperandFinalInputs model ρ) Sum.inr id Finset.univ.toList (sharpOperandFinalRow model ρ)

/-- The sharing in the source's operand-preparation stage. -/
noncomputable def sharpOperandSchedule [Fintype κ] (model : CoefficientModel R S) (ρ : S) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpOperandRegisters (κ := κ) model ρ)
      (Option (Fin (sharpOperandScaleProgram (κ := κ) model ρ).constantCount)) :=
  sharpOperandScaleCall model ρ ++ sharpOperandFinal model ρ

/-- Compile the shared products and all four prepared arrays. -/
noncomputable def sharpOperandProgram [Fintype κ] (model : CoefficientModel R S) (ρ : S) :
    Program R (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpOperandOutput model κ) :=
  let p := sharpOperandScaleProgram (κ := κ) model ρ
  assembleProgram (Fintype.equivFin (SharpOperandRegisters (κ := κ) model ρ))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpOperandSchedule model ρ)
    (fun o => .inr (.inr o))

namespace Statements

/-- The shared matrix program computes its fixed map, with
the exact cost of `2m` coefficient multiplications and full storage. -/
abbrev SharpOperandScaleCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (ρ : S),
  (sharpOperandScaleProgram (κ := κ) model ρ).Computes (sharpOperandScaleMap model ρ) ∧
  (sharpOperandScaleProgram (κ := κ) model ρ).variableProducts = 0 ∧
  (sharpOperandScaleProgram (κ := κ) model ρ).additions = (2 * Fintype.card κ * model.dimension) * (model.dimension - 1) ∧
  (sharpOperandScaleProgram (κ := κ) model ρ).fixedScalarProducts = 2 * Fintype.card κ * model.dimension ^ 2 ∧
  (sharpOperandScaleProgram (κ := κ) model ρ).auxiliaryStorage =
    2 * Fintype.card κ * model.dimension ^ 2 + 2 * Fintype.card κ * model.dimension + model.dimension + 1

/-- Its coordinate value is fixed multiplication of each original
`s_i,t_i` representative, rather than an application of the section
to a variable product in `S`. -/
abbrev SharpOperandScaleValue : Prop := ∀ (model : CoefficientModel R S) (ρ : S)
  (input : Bool × (SharpBIndex κ × Fin model.dimension) → R) (o : SharpOperandScaleIndex model κ),
    sharpOperandScaleMap model ρ input o =
      coefficientFixedMultiply model ρ (fun h => input (o.1.1, (.inr (.inr o.1.2), h))) o.2

/-- The complete child frame and the final four arrays have
safe placements and cannot overwrite their read locations. -/
abbrev SharpOperandPlacements [Fintype κ] : Prop := ∀ (model : CoefficientModel R S) (ρ : S),
  SafePlacement (Sum.inl : (Bool × (SharpBIndex κ × Fin model.dimension)) →
    (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpOperandRegisters (κ := κ) model ρ)
    (Sum.inl : (SharpOperandScaleIndex model κ ⊕ Fin (sharpOperandScaleProgram (κ := κ) model ρ).workspace) →
      SharpOperandRegisters (κ := κ) model ρ) ∧
  SafePlacement (sharpOperandFinalInputs (κ := κ) model ρ)
    (Sum.inr : SharpOperandOutput model κ → SharpOperandRegisters (κ := κ) model ρ)

/-- Four coordinate additions have exact `(0,4md,0)` counts. -/
abbrev SharpOperandFinalCounts [Fintype κ] : Prop := ∀ (model : CoefficientModel R S) (ρ : S),
  (sharpOperandFinal (κ := κ) model ρ).variableProducts = 0 ∧
  (sharpOperandFinal (κ := κ) model ρ).additions = 4 * Fintype.card κ * model.dimension ∧
  (sharpOperandFinal (κ := κ) model ρ).fixedScalarProducts = 0

/-- Arbitrary-old-state correctness for the shared fixed products
and both signs, evaluated as the specified fixed linear map. -/
abbrev SharpOperandScheduleCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (ρ : S)
  (state : (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpOperandRegisters (κ := κ) model ρ → R)
  (o : SharpOperandOutput model κ),
    Schedule.execute (sharpOperandScaleProgram (κ := κ) model ρ).callConstants (sharpOperandSchedule model ρ) state
      (.inr (.inr o)) = sharpOperandMap model ρ (fun j => state (.inl j)) o

/-- The compiled preparation computes exactly the fixed map
used when composing the two recursive calls' linear operands. -/
abbrev SharpOperandProgramCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (ρ : S),
  (sharpOperandProgram (κ := κ) model ρ).Computes (sharpOperandMap model ρ)

/-- Decode the four actual prepared operands as `u±ρs,v±ρt`
over `S`, on every original representative. -/
abbrev SharpOperandProgramDecode [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (ρ : S)
  (input : Bool × (SharpBIndex κ × Fin model.dimension) → R) (sign side : Bool) (i : κ),
    decodeArray model ((sharpOperandProgram (κ := κ) model ρ).run input) (sign, (side, i)) =
      if sign then coefficientDecode model (fun h => input (side, (.inl i, h))) -
        ρ * coefficientDecode model (fun h => input (side, (.inr (.inr i), h)))
      else coefficientDecode model (fun h => input (side, (.inl i, h))) +
        ρ * coefficientDecode model (fun h => input (side, (.inr (.inr i), h)))

/-- Exact shared operand-preparation arithmetic and complete
auxiliary storage. All arithmetic is linear, hence separated. -/
abbrev SharpOperandProgramResources [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (ρ : S),
  (sharpOperandProgram (κ := κ) model ρ).SeparatedProducts ∧
  (sharpOperandProgram (κ := κ) model ρ).variableProducts = 0 ∧
  (sharpOperandProgram (κ := κ) model ρ).additions =
    (2 * Fintype.card κ * model.dimension) * (model.dimension - 1) + 4 * Fintype.card κ * model.dimension ∧
  (sharpOperandProgram (κ := κ) model ρ).fixedScalarProducts = 2 * Fintype.card κ * model.dimension ^ 2 ∧
  (sharpOperandProgram (κ := κ) model ρ).auxiliaryStorage =
    2 * Fintype.card κ * model.dimension ^ 2 + 8 * Fintype.card κ * model.dimension + model.dimension + 2

/-- These actual shared products and additions meet the operand
preparation portion of the source's rows: two fixed coefficient
multiplications and four coefficient additions per vector coordinate. -/
abbrev SharpOperandProgramSourceBounds [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (ρ : S),
  (sharpOperandProgram (κ := κ) model ρ).additions ≤
    2 * (model.dimension ^ 3 - model.dimension) * Fintype.card κ + 4 * model.dimension * Fintype.card κ ∧
  (sharpOperandProgram (κ := κ) model ρ).fixedScalarProducts ≤
    2 * (model.dimension ^ 3 + model.dimension ^ 2) * Fintype.card κ

end Statements
end MachineProofs.CayleyDickson
