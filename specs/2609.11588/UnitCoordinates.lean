module

public import specs.«2609.11588».CoefficientArithmetic
public import specs.Arithmetic.Composition

/-!
# The source's unit-generator inclusion without arithmetic

Source: `sources/2609.11588/main.tex`, the choice
`ζ₁=1,ζ₂,…,ζ_d` in Section 3.1, Algorithm `alg:multiplication`
at the base-ring root, and the root-count proof of Theorem
`thm:arithmetic`. A base-ring coefficient `r` is represented by
one copy in the unit-generator coordinate and zeros elsewhere.
This uses no charged arithmetic. It does not invoke the model's
possibly nonlinear choice of representatives on a variable input.

The actual output-inclusion wrapper executes its base-ring child
and copies its result into these coordinates. Its original child,
all initialized frames, and every fixed zero are counted in storage.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w z
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {ι : Type w} {ο : Type z}

/-- A fixed generator equal to one, as explicitly chosen in the
source. A different fixed ordering of the same generators is harmless. -/
structure CoefficientUnit (model : CoefficientModel R S) where
  index : Fin model.dimension
  generator_eq_one : model.generator index = 1

/-- The source's representative of a base-ring coefficient. -/
def unitCoordinates (model : CoefficientModel R S) (unit : CoefficientUnit model) (r : R) : Fin model.dimension → R :=
  Pi.single unit.index r

/-- Fixed linear inclusion of an entire base-ring array. -/
def unitArrayMap (model : CoefficientModel R S) (unit : CoefficientUnit model) :
    (ι → R) →ₗ[R] (ι × Fin model.dimension → R) :=
  LinearMap.pi (fun j => if j.2 = unit.index then (LinearMap.proj j.1 : (ι → R) →ₗ[R] R) else 0)

/-- Actual array inclusion by copies and fixed zero loads. -/
noncomputable def unitArrayProgram [Fintype ι] (model : CoefficientModel R S) (unit : CoefficientUnit model) :
    Program R ι (ι × Fin model.dimension) :=
  tabulateProgram 1 (fun _ => 0) (fun j => if j.2 = unit.index then .copy j.1 else .constant 0)

/-- The same inclusion for the two separate original operands,
preserving the operand-side labels in the resulting input ports. -/
noncomputable def unitBinaryArrayProgram [Fintype ι] (model : CoefficientModel R S) (unit : CoefficientUnit model) :
    Program R (Bool × ι) (Bool × (ι × Fin model.dimension)) :=
  tabulateProgram 1 (fun _ => 0) (fun j => if j.2.2 = unit.index then .copy (j.1, j.2.1) else .constant 0)

/-- Execute the actual base-ring child on the unit coordinates
and include its outputs in `S` by the source's free representatives.
This is used for `B_n` at the root, so it is still one `R` evaluation. -/
noncomputable def unitLiftProgram [Fintype ο] (model : CoefficientModel R S) (unit : CoefficientUnit model)
    (p : Program R (Bool × ι) ο) : Program R (Bool × (ι × Fin model.dimension)) (ο × Fin model.dimension) :=
  composeProgram (selectProgram p (fun i => (i, unit.index)) id) (unitArrayProgram model unit)

namespace Statements

/-- Every finite coefficient algebra admits the source's choice
of finite generators containing one, without assuming a basis. -/
abbrev UnitCoefficientModelExists [Module.Finite R S] : Prop :=
  ∃ model : CoefficientModel R S, Nonempty (CoefficientUnit model)

/-- Decoding the unit-coordinate representative gives `r·1`. -/
abbrev UnitCoordinatesDecode : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (r : R),
  coefficientDecode model (unitCoordinates model unit r) = algebraMap R S r

/-- Reading its unit-generator entry recovers the original base-ring
coefficient, before applying any coefficient-algebra projection. -/
abbrev UnitCoordinatesRead : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (r : R),
  unitCoordinates model unit r unit.index = r

/-- The fixed array inclusion uses precisely these representatives. -/
abbrev UnitArrayMapCoordinates : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (input : ι → R) (i : ι),
  (fun h => unitArrayMap model unit input (i, h)) = unitCoordinates model unit (input i)

/-- Actual inclusion computes its fixed linear map using zero
variable products, zero additions, zero fixed products and one fixed zero. -/
abbrev UnitArrayProgramCorrect [Fintype ι] [DecidableEq ι] : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model),
  (unitArrayProgram (ι := ι) model unit).Computes (unitArrayMap model unit) ∧
  (unitArrayProgram (ι := ι) model unit).cost = 0 ∧
  (unitArrayProgram (ι := ι) model unit).variableProducts = 0 ∧
  (unitArrayProgram (ι := ι) model unit).additions = 0 ∧
  (unitArrayProgram (ι := ι) model unit).fixedScalarProducts = 0 ∧
  (unitArrayProgram (ι := ι) model unit).auxiliaryStorage = 1

/-- The actual two-operand inclusion is separately linear and
adds no charged arithmetic. Its one fixed zero remains counted. -/
abbrev UnitBinaryArrayProgramCorrect [Fintype ι] [DecidableEq ι] : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model),
  (unitBinaryArrayProgram (ι := ι) model unit).Computes (fun input =>
    pairedInput (unitArrayMap model unit (fun i => input (false, i))) (unitArrayMap model unit (fun i => input (true, i)))) ∧
  (unitBinaryArrayProgram (ι := ι) model unit).cost = 0 ∧
  (unitBinaryArrayProgram (ι := ι) model unit).variableProducts = 0 ∧
  (unitBinaryArrayProgram (ι := ι) model unit).additions = 0 ∧
  (unitBinaryArrayProgram (ι := ι) model unit).fixedScalarProducts = 0 ∧
  (unitBinaryArrayProgram (ι := ι) model unit).auxiliaryStorage = 1

/-- Decoded actual array inclusion is coefficientwise `R→S`. -/
abbrev UnitArrayProgramDecode [Fintype ι] [DecidableEq ι] : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (input : ι → R),
  decodeArray model ((unitArrayProgram model unit).run input) = fun i => algebraMap R S (input i)

/-- The represented base-ring child has its exact output values
as unit-coordinate representatives, with no chosen variable section. -/
abbrev UnitLiftProgramCorrect [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (p : Program R (Bool × ι) ο),
    (unitLiftProgram model unit p).Computes (fun input o =>
      unitCoordinates model unit (p.run (fun j => input (j.1, (j.2, unit.index))) o.1) o.2)

/-- Decoded output of that actual child is its base-ring result
included coefficientwise in `S`. -/
abbrev UnitLiftProgramDecode [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (p : Program R (Bool × ι) ο)
    (input : Bool × (ι × Fin model.dimension) → R),
    decodeArray model ((unitLiftProgram model unit p).run input) =
      fun o => algebraMap R S (p.run (fun j => input (j.1, (j.2, unit.index))) o)

/-- All arithmetic counters of the base-ring child are preserved.
Only actual frames, copies and fixed zero data add storage. -/
abbrev UnitLiftProgramCounts [Fintype ο] : Prop :=
  ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (p : Program R (Bool × ι) ο),
    (unitLiftProgram model unit p).cost = p.cost ∧
    (unitLiftProgram model unit p).variableProducts = p.variableProducts ∧
    (unitLiftProgram model unit p).additions = p.additions ∧
    (unitLiftProgram model unit p).fixedScalarProducts = p.fixedScalarProducts ∧
    (unitLiftProgram model unit p).auxiliaryStorage = p.auxiliaryStorage + 2 * Fintype.card ο + Fintype.card ο * model.dimension + 4

/-- The wrapper preserves every separated multiplication of
its actual base-ring child at the original instruction prefixes. -/
abbrev UnitLiftProgramSeparated [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (p : Program R (Bool × ι) ο), p.SeparatedProducts →
    (unitLiftProgram model unit p).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson
