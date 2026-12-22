module

public import specs.«2609.11588».SharpRootProjection
public import specs.«2609.11588».SharpKernelStep
public import specs.«2609.11588».ArithmeticBounds

/-!
# The sharp two-call root over the original base ring

Source: `sources/2609.11588/main.tex`, the two-call branch of
`AltR_n` in Algorithm `alg:multiplication`, the root-count proof
of Theorem `thm:arithmetic`, and Proposition `prop:workspace`.

Original coefficients enter `S` in the unit-generator coordinate,
using only copies and zero loads. The nonrecursive evaluator still
runs once over `R`, while the two recursive calls run over the
fixed coefficient model and share one child frame and pool. Only
the two vector components are projected by `π`; the base-ring
scalar `λ` is copied. All stages execute actual finite programs.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

/-- Fixed root data and the actual lower coefficient-kernel
program. `parameter` is the current doubling parameter and `weights`
are the nonunit lower pairing weights; `inverseTwoRoot=(2ρ)⁻¹`. -/
structure SharpRootStepData (model : CoefficientModel R S) (κ : Type w) where
  unit : CoefficientUnit model
  projection : S →ₗ[R] R
  projection_one : projection 1 = 1
  root : S
  half : R
  inverseTwoRoot : S
  parameter : R
  weights : κ → R
  pivot : κ
  child : Program R (Bool × (κ × Fin model.dimension)) (κ × Fin model.dimension)

/-- The source's free inclusion of the two original root operands. -/
def sharpRootIncluded (model : CoefficientModel R S) (data : SharpRootStepData model κ)
    (input : Bool × SharpBIndex κ → R) : Bool × (SharpBIndex κ × Fin model.dimension) → R :=
  pairedInput (unitArrayMap model data.unit (fun i => input (false, i)))
    (unitArrayMap model data.unit (fun i => input (true, i)))

/-- Reuse the proved sharp two-call schedule, replacing its
nonrecursive program by one actual `R` evaluation and free inclusion. -/
noncomputable def sharpRootKernelData [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S) (data : SharpRootStepData model κ) :
    SharpKernelStepData model κ where
  root := data.root
  half := data.half
  inverseTwoRoot := data.inverseTwoRoot
  nonrecursive := unitLiftProgram model data.unit (sharpBProgram data.pivot data.parameter data.weights)
  child := data.child

/-- The actual complete root: free original-input inclusion,
the sharp two-call execution, and precisely `2m` projection forms. -/
noncomputable def sharpRootStepProgram [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S) (data : SharpRootStepData model κ) :
    Program R (Bool × SharpBIndex κ) (SharpBIndex κ) :=
  composeProgram (composeProgram (unitBinaryArrayProgram (ι := SharpBIndex κ) model data.unit)
    (sharpKernelStepProgram model (sharpRootKernelData model data)))
      (sharpRootProjectionProgram (κ := κ) model data.unit data.projection)

/-- Input of each actual lower coefficient-kernel call. -/
noncomputable def sharpRootChildInput (model : CoefficientModel R S) (data : SharpRootStepData model κ)
    (input : Bool × SharpBIndex κ → R) (sign : Bool) : Bool × (κ × Fin model.dimension) → R :=
  sharpStepPrepared model data.root (sharpRootIncluded model data input) sign

/-- Decoded vector of one actual lower coefficient-kernel result. -/
noncomputable def sharpRootChildResult [DecidableEq κ] (model : CoefficientModel R S) (data : SharpRootStepData model κ)
    (input : Bool × SharpBIndex κ → R) (sign : Bool) : κ → S :=
  decodeArray model (data.child.run (sharpRootChildInput model data input sign))

/-- The source's two-call root value, with both actual child runs
explicit. `F,λ,G` are computed over `R`; recovery of the recursive
sum/difference uses the fixed `π`. The runs are counted by the program. -/
noncomputable def sharpRootStepValue [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S) (data : SharpRootStepData model κ)
    (input : Bool × SharpBIndex κ → R) : SharpBIndex κ → R :=
  let b := sharpBValue data.parameter data.weights (fun i => input (false, i)) (fun i => input (true, i))
  let zp := sharpRootChildResult model data input false
  let zm := sharpRootChildResult model data input true
  Sum.elim (fun i => b (.inl i) + data.projection ((algebraMap R S data.half) * (zp i + zm i)))
    (Sum.elim (fun _ => b (.inr (.inl ())))
      (fun i => b (.inr (.inr i)) - data.projection (data.inverseTwoRoot * (zp i - zm i))))

namespace Statements

/-- Reading the included unit entries recovers the original
input array exactly, before any arithmetic in `S`. -/
abbrev SharpRootIncludedRead : Prop := ∀ (model : CoefficientModel R S) (data : SharpRootStepData model κ)
  (input : Bool × SharpBIndex κ → R),
    (fun j => sharpRootIncluded model data input (j.1, (j.2, data.unit.index))) = input

/-- Included root operands decode to coefficientwise `R→S`. -/
abbrev SharpRootIncludedDecode : Prop := ∀ (model : CoefficientModel R S) (data : SharpRootStepData model κ)
  (input : Bool × SharpBIndex κ → R) (side : Bool),
    decodeArray model (fun j => sharpRootIncluded model data input (side, j)) = fun i => algebraMap R S (input (side, i))

/-- The actual internal sharp step keeps the scalar result in
the source's unit-coordinate representative, which justifies its
free copy in the final root recovery program. -/
abbrev SharpRootStepScalarRepresentative [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpRootStepData model κ) (input : Bool × SharpBIndex κ → R),
    (fun h => (sharpKernelStepProgram model (sharpRootKernelData model data)).run (sharpRootIncluded model data input) (.inr (.inl ()), h)) =
      unitCoordinates model data.unit (sharpBValue data.parameter data.weights (fun i => input (false, i)) (fun i => input (true, i)) (.inr (.inl ())))

/-- Actual root execution is the source's base-ring nonrecursive
map plus projected recovery of both actually executed child results. -/
abbrev SharpRootStepProgramCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpRootStepData model κ),
    (sharpRootStepProgram model data).Computes (sharpRootStepValue model data)

/-- The same actual root execution recovers the decoded internal
two-call result coefficientwise. The scalar representative lemma
above is what permits the scalar coordinate's free copy. -/
abbrev SharpRootStepProjection [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpRootStepData model κ) (input : Bool × SharpBIndex κ → R),
    (sharpRootStepProgram model data).run input = fun o => data.projection
      (decodeArray model ((sharpKernelStepProgram model (sharpRootKernelData model data)).run
        (sharpRootIncluded model data input)) o)

/-- The source's exact root product count and the stronger actual
matrix counts for its linear work. All child arithmetic is included. -/
abbrev SharpRootStepProgramCounts [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpRootStepData model κ),
  (sharpRootStepProgram model data).variableProducts = 6 * Fintype.card κ + 2 * data.child.variableProducts ∧
  (sharpRootStepProgram model data).additions = (4 * Fintype.card κ - 1) + 2 * data.child.additions +
    3 * Fintype.card κ * model.dimension * (model.dimension - 1) + 8 * Fintype.card κ * model.dimension +
      2 * Fintype.card κ * (model.dimension - 1) ∧
  (sharpRootStepProgram model data).fixedScalarProducts = 3 * Fintype.card κ + 2 * data.child.fixedScalarProducts +
    3 * Fintype.card κ * model.dimension ^ 2 + 3 * Fintype.card κ * model.dimension

/-- Complete storage, counting the nonrecursive evaluator, every
free inclusion/copy frame, the single child frame/pool and projection. -/
abbrev SharpRootStepProgramStorage [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpRootStepData model κ),
    (sharpRootStepProgram model data).auxiliaryStorage = data.child.auxiliaryStorage +
      3 * Fintype.card κ * model.dimension ^ 2 + 40 * Fintype.card κ * model.dimension +
        11 * model.dimension + 24 * Fintype.card κ + 33

/-- The source's displayed root budget dominates the actual
linear arithmetic outside the two actual lower kernel executions. -/
abbrev SharpRootStepSourceBounds [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpRootStepData model κ),
    (sharpRootStepProgram model data).additions ≤ rootAdditionTable model.dimension (Fintype.card κ) + 2 * data.child.additions ∧
    (sharpRootStepProgram model data).fixedScalarProducts ≤ rootFixedTable model.dimension (Fintype.card κ) + 2 * data.child.fixedScalarProducts

/-- Equation `eq:root-bound` for any chosen `β_S≥1`, with both
child costs retained and the source `m+1` lower dimension factor. -/
abbrev SharpRootStepKappaBound [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpRootStepData model κ) (β : ℕ), 1 ≤ β →
    (sharpRootStepProgram model data).additions ≤ arithmeticKappaA model.dimension β * (Fintype.card κ + 1) + 2 * data.child.additions ∧
    (sharpRootStepProgram model data).fixedScalarProducts ≤ arithmeticKappaE model.dimension β * (Fintype.card κ + 1) + 2 * data.child.fixedScalarProducts

/-- Every actual input-dependent root product is separated in
the original `R` operands, provided its actual child is separated. -/
abbrev SharpRootStepProgramSeparated [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpRootStepData model κ), data.child.SeparatedProducts →
    (sharpRootStepProgram model data).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson
