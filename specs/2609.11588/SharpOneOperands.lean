module

public import specs.«2609.11588».UnitCoordinates
public import specs.«2609.11588».SharpOperands

/-!
# Direct preparation of the one-call root's two plus operands

Source: `sources/2609.11588/main.tex`, Corollary `cor:one-call`,
the one-call branch of `AltR_n` in Algorithm `alg:multiplication`,
and the final paragraph of the proof of Theorem `thm:arithmetic`.
The original root coefficients lie in `R`. Each prepared coefficient
is `u_i·1+s_i·ρ` or `v_i·1+t_i·ρ`, so a two-column fixed matrix
over `R` prepares just the two plus arrays. No minus array is formed.
Only the fixed element `ρ` is passed through the chosen section;
all variable representatives are computed by actual arithmetic.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

/-- Each row selects `u_i` and `s_i`, or `v_i` and `t_i`,
from its own original operand. The column flag chooses the term. -/
def sharpOneOperandRead (model : CoefficientModel R S) (o : Bool × (κ × Fin model.dimension)) (column : Bool) :
    Bool × SharpBIndex κ :=
  (o.1, if column then .inr (.inr o.2.1) else .inl o.2.1)

/-- The two fixed columns are the source's unit coordinate
and the chosen representation of the fixed square root `ρ`. -/
def sharpOneOperandMatrix (model : CoefficientModel R S) (unit : CoefficientUnit model) (ρ : S)
    (o : Bool × (κ × Fin model.dimension)) (column : Bool) : R :=
  if column then model.represent ρ o.2.2 else if o.2.2 = unit.index then 1 else 0

/-- Separate fixed linear preparation for either original operand. -/
noncomputable def sharpOneOperandVectorMap (model : CoefficientModel R S) (unit : CoefficientUnit model) (ρ : S) :
    (SharpBIndex κ → R) →ₗ[R] (κ × Fin model.dimension → R) :=
  LinearMap.pi (fun o =>
    (if o.2 = unit.index then (LinearMap.proj (.inl o.1) : (SharpBIndex κ → R) →ₗ[R] R) else 0) +
      model.represent ρ o.2 • (LinearMap.proj (.inr (.inr o.1)) : (SharpBIndex κ → R) →ₗ[R] R))

/-- Actual two-column preparation of precisely the two plus
operands read by the single lower coefficient-kernel call. -/
noncomputable def sharpOneOperandProgram [Fintype κ] (model : CoefficientModel R S) (unit : CoefficientUnit model) (ρ : S) :
    Program R (Bool × SharpBIndex κ) (Bool × (κ × Fin model.dimension)) :=
  efficientMatrixProgram false (sharpOneOperandRead model) (sharpOneOperandMatrix model unit ρ)

namespace Statements

/-- The computed coordinate vector is unit inclusion of `u_i`
plus the variable base scalar `s_i` times the fixed root vector. -/
abbrev SharpOneOperandVectorCoordinates : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model)
  (ρ : S) (x : SharpBIndex κ → R) (i : κ),
  (fun h => sharpOneOperandVectorMap model unit ρ x (i, h)) =
    unitCoordinates model unit (x (.inl i)) + x (.inr (.inr i)) • model.represent ρ

/-- The prepared vector decodes to exactly `u_i+ρs_i`.
No property of the variable section is assumed. -/
abbrev SharpOneOperandVectorDecode : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model)
  (ρ : S) (x : SharpBIndex κ → R) (i : κ),
  coefficientDecode model (fun h => sharpOneOperandVectorMap model unit ρ x (i, h)) =
    algebraMap R S (x (.inl i)) + ρ * algebraMap R S (x (.inr (.inr i)))

/-- Actual plus-only preparation is the pair of separate fixed
linear maps of the original two base-ring operands. -/
abbrev SharpOneOperandProgramCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (ρ : S),
  (sharpOneOperandProgram (κ := κ) model unit ρ).Computes (fun input =>
    pairedInput (sharpOneOperandVectorMap model unit ρ (fun i => input (false, i)))
      (sharpOneOperandVectorMap model unit ρ (fun i => input (true, i))))

/-- Both actual output arrays decode to the two intended
one-call operands, at every stored nonunit coordinate. -/
abbrev SharpOneOperandProgramDecode [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (ρ : S)
    (input : Bool × SharpBIndex κ → R) (side : Bool) (i : κ),
  coefficientDecode model (fun h => (sharpOneOperandProgram (κ := κ) model unit ρ).run input (side, (i, h))) =
    algebraMap R S (input (side, .inl i)) + ρ * algebraMap R S (input (side, .inr (.inr i)))

/-- Exact actual arithmetic: two terms per output coefficient,
only `2m` output vectors of `d` base coefficients, and the full
fixed matrix pool and reused term buffer counted in storage. -/
abbrev SharpOneOperandProgramResources [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (ρ : S),
  (sharpOneOperandProgram (κ := κ) model unit ρ).variableProducts = 0 ∧
  (sharpOneOperandProgram (κ := κ) model unit ρ).additions = 2 * Fintype.card κ * model.dimension ∧
  (sharpOneOperandProgram (κ := κ) model unit ρ).fixedScalarProducts = 4 * Fintype.card κ * model.dimension ∧
  (sharpOneOperandProgram (κ := κ) model unit ρ).auxiliaryStorage = 6 * Fintype.card κ * model.dimension + 3

/-- The actual preparation fits the source's one-call budget:
two fixed multiplications in `S` and two vector additions there.
The direct `R` input allows the stronger counts above. -/
abbrev SharpOneOperandSourceBounds [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (ρ : S),
  (sharpOneOperandProgram (κ := κ) model unit ρ).additions ≤
    2 * Fintype.card κ * (model.dimension ^ 3 - model.dimension) + 2 * Fintype.card κ * model.dimension ∧
  (sharpOneOperandProgram (κ := κ) model unit ρ).fixedScalarProducts ≤
    2 * Fintype.card κ * (model.dimension ^ 3 + model.dimension ^ 2)

end Statements
end MachineProofs.CayleyDickson
