module

public import specs.«2609.11588».SharpOneOperands
public import specs.«2609.11588».ArithmeticBounds
public import specs.Arithmetic.Joins

/-!
# The actual one-call base-ring root step

Source: `sources/2609.11588/main.tex`, Corollary `cor:one-call`,
Algorithm `alg:multiplication`, equation `eq:one-call-counts`, and
the one-call arithmetic and storage arguments.

The root evaluates `B_n` once over `R`, prepares only the two plus
operands, executes the supplied actual coefficient kernel once,
and applies `π₀,π₁` to its result. The two vector updates are over
`R`; the scalar `λ` is copied. The full child execution and every
fixed pool and saved output are included in counts and storage.
Execution and resource identities here require no recovery-map
identities. Identifying the output with the source alternating
product additionally requires precisely the hypotheses of the
already specified and proved `OneCallRoot` identity.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

/-- Fixed one-call data; `projectionZero` recovers the diagonal
part and `projectionOne` recovers the coefficient of the root. -/
structure SharpOneRootData (model : CoefficientModel R S) (κ : Type w) where
  unit : CoefficientUnit model
  root : S
  projectionZero : S →ₗ[R] R
  projectionOne : S →ₗ[R] R
  parameter : R
  weights : κ → R
  pivot : κ
  child : Program R (Bool × (κ × Fin model.dimension)) (κ × Fin model.dimension)

/-- Exactly the two source recovery forms, one for each vector. -/
noncomputable def sharpOneProjectionProgram [Fintype κ] (model : CoefficientModel R S) (π₀ π₁ : S →ₗ[R] R) :
    Program R (κ × Fin model.dimension) (Bool × κ) :=
  efficientMatrixProgram (coefficientPivot model) (fun o h => (o.2, h))
    (fun o h => if o.1 then π₁ (model.generator h) else π₀ (model.generator h))

/-- The complete plus preparation, single actual child run,
and coordinatewise recovery, before combination with `B_n`. -/
noncomputable def sharpOneRootRecursiveProgram [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S)
    (data : SharpOneRootData model κ) : Program R (Bool × SharpBIndex κ) (Bool × κ) :=
  composeProgram (composeProgram (sharpOneOperandProgram (κ := κ) model data.unit data.root) data.child)
    (sharpOneProjectionProgram (κ := κ) model data.projectionZero data.projectionOne)

/-- Final base-ring vector additions/subtractions and scalar copy. -/
def sharpOneRootFinalRow (o : SharpBIndex κ) : InputOperation (SharpBIndex κ ⊕ (Bool × κ)) (Fin 0) :=
  match o with
  | .inl i => .add (.inl o) (.inr (false, i))
  | .inr (.inl _) => .copy (.inl o)
  | .inr (.inr i) => .subtract (.inl o) (.inr (true, i))

/-- Source one-call recombination on saved `B_n` and recovered
vectors: `(F+π₀Z,λ,G-π₁Z)`. -/
def sharpOneRootFinalValue (input : SharpBIndex κ ⊕ (Bool × κ) → R) : SharpBIndex κ → R :=
  Sum.elim (fun i => input (.inl (.inl i)) + input (.inr (false, i)))
    (Sum.elim (fun _ => input (.inl (.inr (.inl ()))))
      (fun i => input (.inl (.inr (.inr i))) - input (.inr (true, i))))

/-- Actual last phase, with no constants and no variable products. -/
noncomputable def sharpOneRootFinalProgram [Fintype κ] :
    Program R (SharpBIndex κ ⊕ (Bool × κ)) (SharpBIndex κ) :=
  tabulateProgram 0 Fin.elim0 sharpOneRootFinalRow

/-- Complete one-call root. Both intermediate programs read
the original external operands, in separate saved actual frames. -/
noncomputable def sharpOneRootProgram [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S)
    (data : SharpOneRootData model κ) : Program R (Bool × SharpBIndex κ) (SharpBIndex κ) :=
  composeProgram (joinProgram (sharpBProgram data.pivot data.parameter data.weights) (sharpOneRootRecursiveProgram model data))
    (sharpOneRootFinalProgram (R := R) (κ := κ))

/-- The actual two plus arrays read by the single child execution. -/
noncomputable def sharpOneRootChildInput [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S)
    (data : SharpOneRootData model κ) (input : Bool × SharpBIndex κ → R) : Bool × (κ × Fin model.dimension) → R :=
  (sharpOneOperandProgram (κ := κ) model data.unit data.root).run input

/-- Decoded output of the single actual coefficient-kernel run. -/
noncomputable def sharpOneRootChildResult [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S)
    (data : SharpOneRootData model κ) (input : Bool × SharpBIndex κ → R) : κ → S :=
  decodeArray model (data.child.run (sharpOneRootChildInput model data input))

/-- The source one-call value, with its sole actual child run
displayed and the original nonrecursive evaluation over `R`. -/
noncomputable def sharpOneRootValue [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S)
    (data : SharpOneRootData model κ) (input : Bool × SharpBIndex κ → R) : SharpBIndex κ → R :=
  let b := sharpBValue data.parameter data.weights (fun i => input (false, i)) (fun i => input (true, i))
  let z := sharpOneRootChildResult model data input
  Sum.elim (fun i => b (.inl i) + data.projectionZero (z i))
    (Sum.elim (fun _ => b (.inr (.inl ()))) (fun i => b (.inr (.inr i)) - data.projectionOne (z i)))

namespace Statements

/-- Actual recovery execution, exactly `2m` fixed forms on `d`
coordinates each, with its complete matrix pool and term buffer. -/
abbrev SharpOneProjectionCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (π₀ π₁ : S →ₗ[R] R),
  (sharpOneProjectionProgram (κ := κ) model π₀ π₁).Computes (fun input o =>
    if o.1 then π₁ (decodeArray model input o.2) else π₀ (decodeArray model input o.2)) ∧
  (sharpOneProjectionProgram (κ := κ) model π₀ π₁).variableProducts = 0 ∧
  (sharpOneProjectionProgram (κ := κ) model π₀ π₁).additions = 2 * Fintype.card κ * (model.dimension - 1) ∧
  (sharpOneProjectionProgram (κ := κ) model π₀ π₁).fixedScalarProducts = 2 * Fintype.card κ * model.dimension ∧
  (sharpOneProjectionProgram (κ := κ) model π₀ π₁).auxiliaryStorage =
    2 * Fintype.card κ * model.dimension + 2 * Fintype.card κ + model.dimension + 1

/-- Actual final-phase correctness and its `2m` base-ring
additions/subtractions. The scalar copy introduces no arithmetic. -/
abbrev SharpOneRootFinalCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  (sharpOneRootFinalProgram (R := R) (κ := κ)).Computes sharpOneRootFinalValue ∧
  (sharpOneRootFinalProgram (R := R) (κ := κ)).variableProducts = 0 ∧
  (sharpOneRootFinalProgram (R := R) (κ := κ)).additions = 2 * Fintype.card κ ∧
  (sharpOneRootFinalProgram (R := R) (κ := κ)).fixedScalarProducts = 0 ∧
  (sharpOneRootFinalProgram (R := R) (κ := κ)).auxiliaryStorage = 0

/-- The complete actual root executes one child and computes
the source's recovered one-call value. -/
abbrev SharpOneRootProgramCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpOneRootData model κ),
  (sharpOneRootProgram model data).Computes (sharpOneRootValue model data)

/-- Exact product and linear counters of the actual one-call
step. There is one occurrence of the child's counts, no halving,
and no minus preparation or discarded recursive execution. -/
abbrev SharpOneRootProgramCounts [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpOneRootData model κ),
  (sharpOneRootProgram model data).variableProducts = 6 * Fintype.card κ + data.child.variableProducts ∧
  (sharpOneRootProgram model data).additions = (4 * Fintype.card κ - 1) + data.child.additions + 4 * Fintype.card κ * model.dimension ∧
  (sharpOneRootProgram model data).fixedScalarProducts = 3 * Fintype.card κ + data.child.fixedScalarProducts + 6 * Fintype.card κ * model.dimension

/-- Complete storage includes every actual stage's fixed pool,
its child frame, all prepared/saved arrays, and all free-copy frames. -/
abbrev SharpOneRootProgramStorage [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpOneRootData model κ),
  (sharpOneRootProgram model data).auxiliaryStorage = data.child.auxiliaryStorage +
    12 * Fintype.card κ * model.dimension + 26 * Fintype.card κ + model.dimension + 23

/-- The actual plus-only schedule satisfies the two-call root's
linear budget, with just one child's arithmetic added. -/
abbrev SharpOneRootSourceBounds [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpOneRootData model κ),
  (sharpOneRootProgram model data).additions ≤ rootAdditionTable model.dimension (Fintype.card κ) + data.child.additions ∧
  (sharpOneRootProgram model data).fixedScalarProducts ≤ rootFixedTable model.dimension (Fintype.card κ) + data.child.fixedScalarProducts

/-- The source's root `κ_A,κ_E` bounds apply to the actual
one-call node, independently of the chosen `β_S≥1`. -/
abbrev SharpOneRootKappaBounds [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpOneRootData model κ) (β : ℕ), 1 ≤ β →
  (sharpOneRootProgram model data).additions ≤ arithmeticKappaA model.dimension β * (Fintype.card κ + 1) + data.child.additions ∧
  (sharpOneRootProgram model data).fixedScalarProducts ≤ arithmeticKappaE model.dimension β * (Fintype.card κ + 1) + data.child.fixedScalarProducts

/-- The complete actual one-call root is separated in the
original operands whenever its sole actual child is separated. -/
abbrev SharpOneRootProgramSeparated [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (data : SharpOneRootData model κ), data.child.SeparatedProducts →
    (sharpOneRootProgram model data).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson
