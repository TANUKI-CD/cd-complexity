module

public import specs.«2609.11588».UnitCoordinates
public import specs.«2609.11588».SharpNonrecursive

/-!
# Projecting only the two recovered root vectors

Source: `sources/2609.11588/main.tex`, the base-ring root in
Algorithm `alg:multiplication` and its `2m` applications of `π`
in the root-count proof of Theorem `thm:arithmetic`.

The `F,G` vectors each have `m=card κ` coefficients over `S`.
The scalar `λ` comes directly from the base-ring nonrecursive
map and is represented in the unit-generator coordinate. It
is copied freely; there is no extra application of `π` at that
coordinate. The projection matrix, complete initialized child
frame and final output array are all included in storage.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

/-- Select the two vectors, excluding the scalar between them. -/
def sharpRootVectorIndex (j : Bool × κ) : SharpBIndex κ := if j.1 then .inr (.inr j.2) else .inl j.2

/-- Actual `2m` fixed projection forms, each using `d-1`
additions and `d` fixed products. -/
noncomputable def sharpRootVectorProjection [Fintype κ] (model : CoefficientModel R S) (π : S →ₗ[R] R) :
    Program R (SharpBIndex κ × Fin model.dimension) (Bool × κ) :=
  efficientMatrixProgram (coefficientPivot model) (fun o h => (sharpRootVectorIndex o, h)) (fun _ h => π (model.generator h))

/-- The fixed root recovery map. Its scalar row is the original
base-ring result's unit entry, while vector rows are applications of `π`. -/
def sharpRootProjectionMap (model : CoefficientModel R S) (unit : CoefficientUnit model) (π : S →ₗ[R] R) :
    (SharpBIndex κ × Fin model.dimension → R) →ₗ[R] (SharpBIndex κ → R) :=
  LinearMap.pi (fun o => match o with
    | .inl _ => (π.comp (coefficientDecode model)).comp (LinearMap.pi (fun h => LinearMap.proj (o, h)))
    | .inr (.inl _) => LinearMap.proj (o, unit.index)
    | .inr (.inr _) => (π.comp (coefficientDecode model)).comp (LinearMap.pi (fun h => LinearMap.proj (o, h))))

/-- Complete vector-projection child frame and the final results. -/
abbrev SharpRootProjectionRegisters [Fintype κ] (model : CoefficientModel R S) (π : S →ₗ[R] R) :=
  ((Bool × κ) ⊕ Fin (sharpRootVectorProjection (κ := κ) model π).workspace) ⊕ SharpBIndex κ

/-- Read either an original represented coordinate or a completed
vector-projection output; neither aliases the final result frame. -/
def sharpRootProjectionFinalInputs [Fintype κ] (model : CoefficientModel R S) (π : S →ₗ[R] R) :
    ((SharpBIndex κ × Fin model.dimension) ⊕ (Bool × κ)) →
      (SharpBIndex κ × Fin model.dimension) ⊕ SharpRootProjectionRegisters (κ := κ) model π :=
  Sum.elim Sum.inl (fun j => .inr (.inl (.inl j)))

/-- Every final row is a free copy. In particular the scalar
uses the unit-generator entry instead of a further projection. -/
def sharpRootProjectionFinalRow [Fintype κ] (model : CoefficientModel R S) (unit : CoefficientUnit model)
    (π : S →ₗ[R] R) (o : SharpBIndex κ) :
    InputOperation ((SharpBIndex κ × Fin model.dimension) ⊕ (Bool × κ))
      (Option (Fin (sharpRootVectorProjection (κ := κ) model π).constantCount)) :=
  match o with
  | .inl i => .copy (.inr (false, i))
  | .inr (.inl _) => .copy (.inl (o, unit.index))
  | .inr (.inr i) => .copy (.inr (true, i))

/-- Actual initialized call for the two projection arrays. -/
noncomputable def sharpRootProjectionCall [Fintype κ] (model : CoefficientModel R S) (π : S →ₗ[R] R) :
    Schedule (SharpBIndex κ × Fin model.dimension) (SharpRootProjectionRegisters (κ := κ) model π)
      (Option (Fin (sharpRootVectorProjection (κ := κ) model π).constantCount)) :=
  (sharpRootVectorProjection (κ := κ) model π).placedCall Sum.inl Sum.inl id

/-- Actual free final copies, including the direct scalar copy. -/
noncomputable def sharpRootProjectionFinal [Fintype κ] (model : CoefficientModel R S) (unit : CoefficientUnit model) (π : S →ₗ[R] R) :
    Schedule (SharpBIndex κ × Fin model.dimension) (SharpRootProjectionRegisters (κ := κ) model π)
      (Option (Fin (sharpRootVectorProjection (κ := κ) model π).constantCount)) :=
  placedArray (sharpRootProjectionFinalInputs model π) Sum.inr id Finset.univ.toList (sharpRootProjectionFinalRow model unit π)

/-- All projection and result-copy work in execution order. -/
noncomputable def sharpRootProjectionSchedule [Fintype κ] (model : CoefficientModel R S) (unit : CoefficientUnit model) (π : S →ₗ[R] R) :
    Schedule (SharpBIndex κ × Fin model.dimension) (SharpRootProjectionRegisters (κ := κ) model π)
      (Option (Fin (sharpRootVectorProjection (κ := κ) model π).constantCount)) :=
  sharpRootProjectionCall model π ++ sharpRootProjectionFinal model unit π

/-- The complete actual source root projection program. -/
noncomputable def sharpRootProjectionProgram [Fintype κ] (model : CoefficientModel R S) (unit : CoefficientUnit model) (π : S →ₗ[R] R) :
    Program R (SharpBIndex κ × Fin model.dimension) (SharpBIndex κ) :=
  assembleProgram (Fintype.equivFin (SharpRootProjectionRegisters (κ := κ) model π))
    (Fintype.equivFin (Option (Fin (sharpRootVectorProjection (κ := κ) model π).constantCount)))
    (sharpRootVectorProjection (κ := κ) model π).callConstants (sharpRootProjectionSchedule model unit π) (fun o => .inr (.inr o))

namespace Statements

/-- Actual projection forms and their exact separate arithmetic,
constant pool and writable buffer sizes. -/
abbrev SharpRootVectorProjectionCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S) (π : S →ₗ[R] R),
  (sharpRootVectorProjection (κ := κ) model π).Computes (fun input o => π (coefficientDecode model (fun h => input (sharpRootVectorIndex o, h)))) ∧
  (sharpRootVectorProjection (κ := κ) model π).variableProducts = 0 ∧
  (sharpRootVectorProjection (κ := κ) model π).additions = 2 * Fintype.card κ * (model.dimension - 1) ∧
  (sharpRootVectorProjection (κ := κ) model π).fixedScalarProducts = 2 * Fintype.card κ * model.dimension ∧
  (sharpRootVectorProjection (κ := κ) model π).constantCount = 2 * Fintype.card κ * model.dimension + 1 ∧
  (sharpRootVectorProjection (κ := κ) model π).workspace = 2 * Fintype.card κ + model.dimension

/-- Both complete frames are safe for their actual read locations. -/
abbrev SharpRootProjectionPlacements [Fintype κ] : Prop := ∀ (model : CoefficientModel R S) (π : S →ₗ[R] R),
  SafePlacement (Sum.inl : (SharpBIndex κ × Fin model.dimension) →
    (SharpBIndex κ × Fin model.dimension) ⊕ SharpRootProjectionRegisters (κ := κ) model π)
    (Sum.inl : ((Bool × κ) ⊕ Fin (sharpRootVectorProjection (κ := κ) model π).workspace) → SharpRootProjectionRegisters (κ := κ) model π) ∧
  SafePlacement (sharpRootProjectionFinalInputs (κ := κ) model π) (Sum.inr : SharpBIndex κ → SharpRootProjectionRegisters (κ := κ) model π)

/-- All final result copies have zero arithmetic counts. -/
abbrev SharpRootProjectionFinalCounts [Fintype κ] : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model) (π : S →ₗ[R] R),
  (sharpRootProjectionFinal (κ := κ) model unit π).cost = 0 ∧
  (sharpRootProjectionFinal (κ := κ) model unit π).variableProducts = 0 ∧
  (sharpRootProjectionFinal (κ := κ) model unit π).additions = 0 ∧
  (sharpRootProjectionFinal (κ := κ) model unit π).fixedScalarProducts = 0

/-- Arbitrary-old-state correctness of actual projection and copying. -/
abbrev SharpRootProjectionScheduleCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S)
  (unit : CoefficientUnit model) (π : S →ₗ[R] R)
  (state : (SharpBIndex κ × Fin model.dimension) ⊕ SharpRootProjectionRegisters (κ := κ) model π → R) (o : SharpBIndex κ),
    Schedule.execute (sharpRootVectorProjection (κ := κ) model π).callConstants (sharpRootProjectionSchedule model unit π) state
      (.inr (.inr o)) = sharpRootProjectionMap model unit π (fun i => state (.inl i)) o

/-- Compiled execution of the precise source root projection. -/
abbrev SharpRootProjectionProgramCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S)
  (unit : CoefficientUnit model) (π : S →ₗ[R] R),
    (sharpRootProjectionProgram (κ := κ) model unit π).Computes (sharpRootProjectionMap model unit π)

/-- The source's `2m` forms, with no extra scalar projection,
and the entire actual auxiliary storage. -/
abbrev SharpRootProjectionProgramResources [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S)
  (unit : CoefficientUnit model) (π : S →ₗ[R] R),
  (sharpRootProjectionProgram (κ := κ) model unit π).variableProducts = 0 ∧
  (sharpRootProjectionProgram (κ := κ) model unit π).additions = 2 * Fintype.card κ * (model.dimension - 1) ∧
  (sharpRootProjectionProgram (κ := κ) model unit π).fixedScalarProducts = 2 * Fintype.card κ * model.dimension ∧
  (sharpRootProjectionProgram (κ := κ) model unit π).auxiliaryStorage =
    2 * Fintype.card κ * model.dimension + 6 * Fintype.card κ + model.dimension + 3

/-- On the root's unit-coordinate scalar representative, copying
that entry is equal to applying `π`, provided `π(1)=1`. -/
abbrev SharpRootProjectionUnitScalar [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S)
  (unit : CoefficientUnit model) (π : S →ₗ[R] R), π 1 = 1 →
  ∀ (input : SharpBIndex κ × Fin model.dimension → R) (r : R),
    (fun h => input (.inr (.inl ()), h)) = unitCoordinates model unit r →
      (sharpRootProjectionProgram (κ := κ) model unit π).run input = fun o => π (coefficientDecode model (fun h => input (o, h)))

end Statements
end MachineProofs.CayleyDickson
