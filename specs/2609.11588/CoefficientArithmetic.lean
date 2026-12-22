module

public import specs.«2609.11588».CoefficientFormula
public import specs.Arithmetic.EfficientMatrices
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Counted linear arithmetic for general coefficient fusion

Source: `sources/2609.11588/main.tex`, "Arithmetic in S" and the
input-form/output-reconstruction rows of Theorem `thm:arithmetic`.
The fixed finite generator model need not be free. Every operation
below is an actual base-ring program; fixed representations are used
only for constants. Each row starts from its first term, attaining
the source's `d-1` or `β_S-1` additions.

For a fixed element `c`, its matrix columns are the fixed coordinates
of `cζ_i`. Precomputing those columns is allowed by the source's fixed
data convention and gives counts no larger than its displayed
`(0,d³-d,d³+d²)` bound. The entire matrix remains counted in storage.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The first fixed generator coordinate, used to initialize a
nonempty linear-form sum without an extra addition. -/
def coefficientPivot (model : CoefficientModel R S) : Fin model.dimension := ⟨0, model.dimension_pos⟩

/-- Fixed multiplication in `S`, evaluated as its fixed matrix on
the chosen representatives. All matrix columns concern fixed elements. -/
noncomputable def efficientCoefficientFixedProgram (model : CoefficientModel R S) (c : S) :
    Program R (Fin model.dimension) (Fin model.dimension) :=
  efficientMatrixProgram (coefficientPivot model) (fun _ => id)
    (fun h i => model.represent (c * model.generator i) h)

/-- The source's projection `π` as a fixed linear form on `d`
base-ring coordinates, with exact `(0,d-1,d)` arithmetic. -/
noncomputable def efficientCoefficientProjectionProgram (model : CoefficientModel R S) (π : S →ₗ[R] R) :
    Program R (Fin model.dimension) Unit :=
  efficientMatrixProgram (coefficientPivot model) (fun _ => id) (fun _ i => π (model.generator i))

/-- Apply a family of `β` fixed forms to each of `q` represented
coefficients. Different coefficients may use different form families,
so the two operands can use the source's `α_ℓ` and `β_ℓ` separately. -/
noncomputable def coefficientFormsProgram (model : CoefficientModel R S) {κ : Type w} [Fintype κ]
    (β : ℕ) (forms : κ → Fin β → (Fin model.dimension → R) →ₗ[R] R) :
    Program R (κ × Fin model.dimension) (κ × Fin β) :=
  efficientMatrixProgram (coefficientPivot model) (fun o h => (o.1, h))
    (fun o h => forms o.1 o.2 (Pi.single h 1))

/-- Reconstruct each of `q` coefficient-algebra outputs from its
`β` base-ring values and the fixed coordinate vectors of `c_ℓ`.
The positivity hypothesis supplies the first reconstruction term. -/
noncomputable def coefficientFormulaReconstructionProgram (model : CoefficientModel R S) {κ : Type w} [Fintype κ]
    (β : ℕ) (hβ : 0 < β) (weights : Fin β → S) :
    Program R (κ × Fin β) (κ × Fin model.dimension) :=
  efficientMatrixProgram ⟨0, hβ⟩ (fun o j => (o.1, j)) (fun o j => model.represent (weights j) o.2)

/-- Coordinatewise scaling, including halving when the fixed
scalar is the base-ring inverse of two. Its pool has just that scalar. -/
noncomputable def coefficientScaleProgram (model : CoefficientModel R S) (r : R) :
    Program R (Fin model.dimension) (Fin model.dimension) :=
  tabulateProgram 1 (fun _ => r) (fun i => .scale 0 i)

namespace Statements

/-- Coordinates of a fixed linear form are its values on the
standard basis. This is the matrix used for the source's input forms. -/
abbrev CoefficientLinearFormCoordinates : Prop := ∀ (model : CoefficientModel R S)
  (L : (Fin model.dimension → R) →ₗ[R] R) (a : Fin model.dimension → R),
    (∑ i, L (Pi.single i 1) * a i) = L a

/-- Actual fixed multiplication has exact counts
`(0,d(d-1),d²)`, and its complete fixed matrix and buffer are counted. -/
abbrev EfficientCoefficientFixedCorrect : Prop := ∀ (model : CoefficientModel R S) (c : S),
  (efficientCoefficientFixedProgram model c).Computes (coefficientFixedMultiply model c) ∧
  (efficientCoefficientFixedProgram model c).variableProducts = 0 ∧
  (efficientCoefficientFixedProgram model c).additions = model.dimension * (model.dimension - 1) ∧
  (efficientCoefficientFixedProgram model c).fixedScalarProducts = model.dimension ^ 2 ∧
  (efficientCoefficientFixedProgram model c).auxiliaryStorage = model.dimension ^ 2 + 2 * model.dimension + 1

/-- Decoding fixed multiplication gives `c·a` in `S` on every
coordinate representative, regardless of nonuniqueness. -/
abbrev EfficientCoefficientFixedDecode : Prop := ∀ (model : CoefficientModel R S) (c : S)
  (a : Fin model.dimension → R),
    coefficientDecode model ((efficientCoefficientFixedProgram model c).run a) = c * coefficientDecode model a

/-- The actual fixed-multiplication program meets the source's
displayed bounds `(0,d³-d,d³+d²)`, using the stronger matrix counts. -/
abbrev CoefficientFixedSourceBounds : Prop := ∀ (model : CoefficientModel R S) (c : S),
  (efficientCoefficientFixedProgram model c).variableProducts = 0 ∧
  (efficientCoefficientFixedProgram model c).additions ≤ model.dimension ^ 3 - model.dimension ∧
  (efficientCoefficientFixedProgram model c).fixedScalarProducts ≤ model.dimension ^ 3 + model.dimension ^ 2

/-- The source's `π` costs exactly `d-1` additions and `d`
fixed products in the actual compiled linear-form program. -/
abbrev EfficientCoefficientProjectionCorrect : Prop := ∀ (model : CoefficientModel R S) (π : S →ₗ[R] R),
  (efficientCoefficientProjectionProgram model π).Computes (fun a _ => coefficientProjection model π a) ∧
  (efficientCoefficientProjectionProgram model π).variableProducts = 0 ∧
  (efficientCoefficientProjectionProgram model π).additions = model.dimension - 1 ∧
  (efficientCoefficientProjectionProgram model π).fixedScalarProducts = model.dimension ∧
  (efficientCoefficientProjectionProgram model π).auxiliaryStorage = 2 * model.dimension + 2

/-- Projection of the decoded coefficient is exactly the actual
program's scalar output. -/
abbrev EfficientCoefficientProjectionDecode : Prop := ∀ (model : CoefficientModel R S) (π : S →ₗ[R] R)
  (a : Fin model.dimension → R), (efficientCoefficientProjectionProgram model π).run a () = π (coefficientDecode model a)

/-- The input forms of general fusion have exact counts
`(0,qβ(d-1),qβd)`. Taking `q` to include the operand side gives
the source's `2qβ_S` separate forms with exactly those row costs. -/
abbrev CoefficientFormsProgramCorrect {κ : Type w} [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (forms : κ → Fin β → (Fin model.dimension → R) →ₗ[R] R),
    (coefficientFormsProgram model β forms).Computes (fun input o => forms o.1 o.2 (fun h => input (o.1, h))) ∧
    (coefficientFormsProgram model β forms).variableProducts = 0 ∧
    (coefficientFormsProgram model β forms).additions = (Fintype.card κ * β) * (model.dimension - 1) ∧
    (coefficientFormsProgram model β forms).fixedScalarProducts = (Fintype.card κ * β) * model.dimension ∧
    (coefficientFormsProgram model β forms).auxiliaryStorage =
      (Fintype.card κ * β) * model.dimension + Fintype.card κ * β + model.dimension + 1

/-- The fixed reconstruction row in general fusion has exact
counts `(0,qd(β-1),qdβ)`. Its matrix, output frame and one reused
`β`-term buffer are included in auxiliary storage. -/
abbrev CoefficientReconstructionCorrect {κ : Type w} [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (weights : Fin β → S),
    (coefficientFormulaReconstructionProgram (κ := κ) model β hβ weights).Computes (fun input o =>
      coefficientLinearCombination model weights (fun j => input (o.1, j)) o.2) ∧
    (coefficientFormulaReconstructionProgram (κ := κ) model β hβ weights).variableProducts = 0 ∧
    (coefficientFormulaReconstructionProgram (κ := κ) model β hβ weights).additions =
      (Fintype.card κ * model.dimension) * (β - 1) ∧
    (coefficientFormulaReconstructionProgram (κ := κ) model β hβ weights).fixedScalarProducts =
      (Fintype.card κ * model.dimension) * β ∧
    (coefficientFormulaReconstructionProgram (κ := κ) model β hβ weights).auxiliaryStorage =
      (Fintype.card κ * model.dimension) * β + Fintype.card κ * model.dimension + β + 1

/-- Decoding the actual reconstruction gives the source's fixed
linear combination of the `β` scalar results in `S`. -/
abbrev CoefficientReconstructionDecode {κ : Type w} [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (weights : Fin β → S) (input : κ × Fin β → R),
    decodeArray model ((coefficientFormulaReconstructionProgram (κ := κ) model β hβ weights).run input) =
      fun i => ∑ j, input (i, j) • weights j

/-- Halving/scaling the represented coefficient costs `(0,0,d)`
and decodes to the actual fixed base-ring scalar action in `S`. -/
abbrev CoefficientScaleProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (r : R),
  (coefficientScaleProgram model r).Computes (fun a => r • a) ∧
  (coefficientScaleProgram model r).variableProducts = 0 ∧
  (coefficientScaleProgram model r).additions = 0 ∧
  (coefficientScaleProgram model r).fixedScalarProducts = model.dimension ∧
  (coefficientScaleProgram model r).auxiliaryStorage = 1 ∧
  ∀ a, coefficientDecode model ((coefficientScaleProgram model r).run a) = r • coefficientDecode model a

/-- The source's addition in `S` costs `(0,d,0)` on coordinate
representatives. Subtraction has the same exact instruction counts;
correctness of both pointwise programs is specified in `Tabulation`. -/
abbrev CoefficientAdditionSourceCounts : Prop := ∀ model : CoefficientModel R S,
  (pointwiseAddProgram R (Fin model.dimension)).variableProducts = 0 ∧
  (pointwiseAddProgram R (Fin model.dimension)).additions = model.dimension ∧
  (pointwiseAddProgram R (Fin model.dimension)).fixedScalarProducts = 0 ∧
  (pointwiseSubtractProgram R (Fin model.dimension)).variableProducts = 0 ∧
  (pointwiseSubtractProgram R (Fin model.dimension)).additions = model.dimension ∧
  (pointwiseSubtractProgram R (Fin model.dimension)).fixedScalarProducts = 0

end Statements
end MachineProofs.CayleyDickson
