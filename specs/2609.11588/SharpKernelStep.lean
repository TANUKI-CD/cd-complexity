module

public import specs.«2609.11588».SharpFusion
public import specs.«2609.11588».SharpRecombination

/-!
# One sharp two-call kernel step

Source: `sources/2609.11588/main.tex`, Algorithm `alg:multiplication`,
equations `eq:general-fusion`, `eq:zpm`, `eq:two-call-formula`,
and the shared-child-frame convention of Proposition `prop:workspace`.

The nonrecursive and recursive subroutines below are actual finite
programs. Each one's instructions, constants and workspace are included
in the compiled parent. Both child calls share one initialized frame
and pool; the batch saves its results before reuse. The preparation
computes both signs from shared fixed products. The last call is the
sharp linear recombination proved separately.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

/-- Fixed data and actual subroutines of one source kernel step.
`inverseTwoRoot` is `(2ρ)⁻¹`; its required algebraic identity is
used when proving the recursive algorithm's value, not assumed by
this finite-program composition. -/
structure SharpKernelStepData (model : CoefficientModel R S) (κ : Type w) where
  root : S
  half : R
  inverseTwoRoot : S
  nonrecursive : Program R (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpBIndex κ × Fin model.dimension)
  child : Program R (Bool × (κ × Fin model.dimension)) (κ × Fin model.dimension)

/-- Complete frames of the nonrecursive call, shared-root
preparation, two-call batch, and final recombination. -/
abbrev SharpKernelStepRegisters [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ) :=
  ((SharpBIndex κ × Fin model.dimension) ⊕ Fin data.nonrecursive.workspace) ⊕
    ((SharpOperandOutput model κ ⊕ Fin (sharpOperandProgram (κ := κ) model data.root).workspace) ⊕
      (((Fin 2 × (κ × Fin model.dimension)) ⊕ Fin (batchProgram data.child 2).workspace) ⊕
        ((SharpBIndex κ × Fin model.dimension) ⊕
          Fin (sharpRecombinationProgram (κ := κ) model data.half data.inverseTwoRoot).workspace)))

/-- One extended constant pool for each complete stage. In
particular the two recursive calls share the same child pool. -/
abbrev SharpKernelStepPool [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ) :=
  Option (Fin data.nonrecursive.constantCount) ⊕
    (Option (Fin (sharpOperandProgram (κ := κ) model data.root).constantCount) ⊕
      (Option (Fin (batchProgram data.child 2).constantCount) ⊕
        Option (Fin (sharpRecombinationProgram (κ := κ) model data.half data.inverseTwoRoot).constantCount)))

/-- Logical-register equality is fixed combinatorial data. -/
noncomputable instance [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ) :
    DecidableEq (SharpKernelStepRegisters model data) := Classical.decEq _

/-- The complete nonrecursive frame. -/
def sharpStepNonrecursiveFrame [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ)
    (r : (SharpBIndex κ × Fin model.dimension) ⊕ Fin data.nonrecursive.workspace) : SharpKernelStepRegisters model data := .inl r

/-- The complete preparation frame, including all four arrays. -/
def sharpStepOperandFrame [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ)
    (r : SharpOperandOutput model κ ⊕ Fin (sharpOperandProgram (κ := κ) model data.root).workspace) :
    SharpKernelStepRegisters model data := .inr (.inl r)

/-- Batch outputs and its single reused child frame. -/
def sharpStepChildFrame [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ)
    (r : (Fin 2 × (κ × Fin model.dimension)) ⊕ Fin (batchProgram data.child 2).workspace) :
    SharpKernelStepRegisters model data := .inr (.inr (.inl r))

/-- The complete final linear recombination frame. -/
def sharpStepRecombinationFrame [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ)
    (r : (SharpBIndex κ × Fin model.dimension) ⊕
      Fin (sharpRecombinationProgram (κ := κ) model data.half data.inverseTwoRoot).workspace) :
    SharpKernelStepRegisters model data := .inr (.inr (.inr r))

/-- All stage constants, fixed before the original operands. -/
noncomputable def sharpStepConstants [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ) :
    SharpKernelStepPool model data → R :=
  Sum.elim data.nonrecursive.callConstants (Sum.elim (sharpOperandProgram (κ := κ) model data.root).callConstants
    (Sum.elim (batchProgram data.child 2).callConstants
      (sharpRecombinationProgram (κ := κ) model data.half data.inverseTwoRoot).callConstants))

/-- The batch reads the prepared operands for its sign. The fixed
equivalence labels the two calls by `false` (plus), `true` (minus). -/
def sharpStepChildInputs [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ)
    (j : Bool × (Fin 2 × (κ × Fin model.dimension))) :
    (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpKernelStepRegisters model data :=
  .inr (sharpStepOperandFrame model data (.inl ((finTwoEquiv j.2.1, (j.1, j.2.2.1)), j.2.2.2)))

/-- Final recombination reads the nonrecursive result and the
two saved child vectors, without overwriting either. -/
def sharpStepRecombinationInputs [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ)
    (j : SharpRecombinationInput model κ) :
    (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpKernelStepRegisters model data :=
  match j.1 with
  | .inl o => .inr (sharpStepNonrecursiveFrame model data (.inl (o, j.2)))
  | .inr (sign, i) => .inr (sharpStepChildFrame model data (.inl (finTwoEquiv.symm sign, (i, j.2))))

/-- Complete nonrecursive call on the original operands. -/
noncomputable def sharpStepNonrecursiveCall [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpKernelStepRegisters model data) (SharpKernelStepPool model data) :=
  data.nonrecursive.placedCall Sum.inl (sharpStepNonrecursiveFrame model data) Sum.inl

/-- Complete shared-root preparation on the original operands. -/
noncomputable def sharpStepOperandCall [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpKernelStepRegisters model data) (SharpKernelStepPool model data) :=
  (sharpOperandProgram (κ := κ) model data.root).placedCall Sum.inl (sharpStepOperandFrame model data) (fun c => .inr (.inl c))

/-- The two actual recursive executions, sharing one child frame. -/
noncomputable def sharpStepChildCall [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpKernelStepRegisters model data) (SharpKernelStepPool model data) :=
  (batchProgram data.child 2).placedCall (sharpStepChildInputs model data) (sharpStepChildFrame model data) (fun c => .inr (.inr (.inl c)))

/-- Complete sharp recombination of the saved results. -/
noncomputable def sharpStepRecombinationCall [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpKernelStepRegisters model data) (SharpKernelStepPool model data) :=
  (sharpRecombinationProgram (κ := κ) model data.half data.inverseTwoRoot).placedCall
    (sharpStepRecombinationInputs model data) (sharpStepRecombinationFrame model data) (fun c => .inr (.inr (.inr c)))

/-- All complete stages in their actual execution order. -/
noncomputable def sharpKernelStepSchedule [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpKernelStepRegisters model data) (SharpKernelStepPool model data) :=
  sharpStepNonrecursiveCall model data ++ sharpStepOperandCall model data ++ sharpStepChildCall model data ++
    sharpStepRecombinationCall model data

/-- Compile the actual sharp two-call step. -/
noncomputable def sharpKernelStepProgram [Fintype κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ) :
    Program R (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpBIndex κ × Fin model.dimension) :=
  assembleProgram (Fintype.equivFin (SharpKernelStepRegisters model data)) (Fintype.equivFin (SharpKernelStepPool model data))
    (sharpStepConstants model data) (sharpKernelStepSchedule model data)
    (fun o => .inr (sharpStepRecombinationFrame model data (.inl o)))

/-- Inputs of one actual child call, as the proved preparation map. -/
noncomputable def sharpStepPrepared (model : CoefficientModel R S) (ρ : S)
    (input : Bool × (SharpBIndex κ × Fin model.dimension) → R) (sign : Bool) : Bool × (κ × Fin model.dimension) → R :=
  fun j => sharpOperandMap model ρ input ((sign, (j.1, j.2.1)), j.2.2)

/-- Actual nonrecursive and child results in the final call's
address order. Both child results are actual program runs. -/
noncomputable def sharpStepData [DecidableEq κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ)
    (input : Bool × (SharpBIndex κ × Fin model.dimension) → R) : SharpRecombinationInput model κ → R :=
  fun j => match j.1 with
  | .inl o => data.nonrecursive.run input (o, j.2)
  | .inr (sign, i) => data.child.run (sharpStepPrepared model data.root input sign) (i, j.2)

/-- The actual staged value, using the verified fixed recombination. -/
noncomputable def sharpStepResult [DecidableEq κ] (model : CoefficientModel R S) (data : SharpKernelStepData model κ)
    (input : Bool × (SharpBIndex κ × Fin model.dimension) → R) : SharpBIndex κ × Fin model.dimension → R :=
  sharpRecombinationMap model data.half data.inverseTwoRoot (sharpStepData model data input)

/-- A one-operand fixed linear map for both signs, obtained by
lifting that operand to both input-side labels and selecting one
side of the proved preparation map. -/
noncomputable def sharpStepOperandMap (model : CoefficientModel R S) (ρ : S) :
    (SharpBIndex κ × Fin model.dimension → R) →ₗ[R] (Fin 2 × (κ × Fin model.dimension) → R) :=
  LinearMap.pi (fun j => (LinearMap.proj ((finTwoEquiv j.1, (false, j.2.1)), j.2.2)).comp
    ((sharpOperandMap model ρ).comp (LinearMap.pi (fun a => LinearMap.proj a.2))))

namespace Statements

/-- Both signs at either operand side depend on that original
operand alone through the displayed fixed linear map. -/
abbrev SharpStepPreparedIndependent : Prop := ∀ (model : CoefficientModel R S) (ρ : S)
  (x y : SharpBIndex κ × Fin model.dimension → R) (side : Bool) (j : Fin 2 × (κ × Fin model.dimension)),
    sharpStepPrepared model ρ (pairedInput x y) (finTwoEquiv j.1) (side, j.2) =
      if side then sharpStepOperandMap model ρ y j else sharpStepOperandMap model ρ x j

/-- The four complete frames are injective and disjoint from
their actual reads, including all saved intermediate arrays. -/
abbrev SharpKernelStepPlacements [Fintype κ] : Prop := ∀ (model : CoefficientModel R S) (data : SharpKernelStepData model κ),
  SafePlacement (Sum.inl : (Bool × (SharpBIndex κ × Fin model.dimension)) →
    (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpKernelStepRegisters model data) (sharpStepNonrecursiveFrame model data) ∧
  SafePlacement (Sum.inl : (Bool × (SharpBIndex κ × Fin model.dimension)) →
    (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpKernelStepRegisters model data) (sharpStepOperandFrame model data) ∧
  SafePlacement (sharpStepChildInputs model data) (sharpStepChildFrame model data) ∧
  SafePlacement (sharpStepRecombinationInputs model data) (sharpStepRecombinationFrame model data)

/-- The schedule computes the actual staged value, from arbitrary
old contents in all writable frames. -/
abbrev SharpKernelStepScheduleCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S)
  (data : SharpKernelStepData model κ)
  (state : (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpKernelStepRegisters model data → R)
  (o : SharpBIndex κ × Fin model.dimension),
    Schedule.execute (sharpStepConstants model data) (sharpKernelStepSchedule model data) state
      (.inr (sharpStepRecombinationFrame model data (.inl o))) = sharpStepResult model data (fun j => state (.inl j)) o

/-- Complete actual compiled execution. -/
abbrev SharpKernelStepProgramCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S)
  (data : SharpKernelStepData model κ), (sharpKernelStepProgram model data).Computes (sharpStepResult model data)

/-- Decoded execution is the source's recombination of the
actual nonrecursive and recursive child results supplied by this step. -/
abbrev SharpKernelStepProgramDecode [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S)
  (data : SharpKernelStepData model κ) (input : Bool × (SharpBIndex κ × Fin model.dimension) → R),
    decodeArray model ((sharpKernelStepProgram model data).run input) =
      sharpRecombinationValue (algebraMap R S data.half) data.inverseTwoRoot (decodeArray model (sharpStepData model data input))

/-- Exact products and linear arithmetic of the parent, with
both child executions and every local linear stage charged. -/
abbrev SharpKernelStepProgramCounts [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S)
  (data : SharpKernelStepData model κ),
  (sharpKernelStepProgram model data).variableProducts = data.nonrecursive.variableProducts + 2 * data.child.variableProducts ∧
  (sharpKernelStepProgram model data).additions = data.nonrecursive.additions + 2 * data.child.additions +
    3 * Fintype.card κ * model.dimension * (model.dimension - 1) + 8 * Fintype.card κ * model.dimension ∧
  (sharpKernelStepProgram model data).fixedScalarProducts = data.nonrecursive.fixedScalarProducts + 2 * data.child.fixedScalarProducts +
    3 * Fintype.card κ * model.dimension ^ 2 + Fintype.card κ * model.dimension

/-- Entire storage, including the nonrecursive and single child
pools, every initialized complete frame and all saved arrays. -/
abbrev SharpKernelStepProgramStorage [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S)
  (data : SharpKernelStepData model κ),
    (sharpKernelStepProgram model data).auxiliaryStorage = data.nonrecursive.auxiliaryStorage + data.child.auxiliaryStorage +
      3 * Fintype.card κ * model.dimension ^ 2 + 28 * Fintype.card κ * model.dimension + 5 * model.dimension + 10

/-- Separated nonrecursive and child products remain separated
in the actual parent prefixes, despite saved nonlinear values. -/
abbrev SharpKernelStepProgramSeparated [Fintype κ] [DecidableEq κ] : Prop := ∀ (model : CoefficientModel R S)
  (data : SharpKernelStepData model κ), data.nonrecursive.SeparatedProducts → data.child.SeparatedProducts →
    (sharpKernelStepProgram model data).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson
