module

public import specs.«2609.11588».CoefficientArithmetic
public import specs.«2609.11588».SharpNonrecursive
public import specs.Arithmetic.BatchedCalls

/-!
# The actual chosen-formula evaluator of the nonrecursive map

Source: `sources/2609.11588/main.tex`, equation `eq:general-fusion`,
and the first three rows of the work-per-call table in the proof of
Theorem `thm:arithmetic`. Write `m = card κ`, `q = 2m+1`, `d` for
the number of coefficient generators, and `β` for the chosen formula
length. These definitions emit the input forms, the `β` base-ring
calls, and the fixed reconstruction, in that order.

Each stage is a complete initialized program call. The middle stage
reuses one child frame and constant pool. All three outer frames,
their saved outputs, and their pools are included in storage. No
uniqueness of coefficient representatives is assumed.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {κ : Type w}

/-- The source's `α_ℓ` is applied only to the first operand;
`β_ℓ` is applied only to the second. -/
def sharpFusionForms (model : CoefficientModel R S) {β : ℕ} (formula : CoefficientFormula model β)
    (j : Bool × SharpBIndex κ) (ell : Fin β) : (Fin model.dimension → R) →ₗ[R] R :=
  if j.1 then formula.right ell else formula.left ell

/-- Actual input-form program, with the operand side included in
the row index. It emits exactly `2qβ` fixed linear forms. -/
noncomputable def sharpFusionPreparation [Fintype κ] (model : CoefficientModel R S) (β : ℕ)
    (formula : CoefficientFormula model β) :
    Program R ((Bool × SharpBIndex κ) × Fin model.dimension) ((Bool × SharpBIndex κ) × Fin β) :=
  coefficientFormsProgram model β (sharpFusionForms model formula)

/-- Actual output reconstruction, with one row per represented
output coordinate and the source's fixed `c_ℓ` as coefficients. -/
noncomputable def sharpFusionReconstruction [Fintype κ] (model : CoefficientModel R S) (β : ℕ)
    (hβ : 0 < β) (formula : CoefficientFormula model β) :
    Program R (SharpBIndex κ × Fin β) (SharpBIndex κ × Fin model.dimension) :=
  coefficientFormulaReconstructionProgram model β hβ formula.weight

/-- Three disjoint complete stage frames. The middle stage contains
the saved `β` results and just one reusable base-ring child frame. -/
abbrev SharpFusionRegisters [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)) :=
  (((Bool × SharpBIndex κ) × Fin β) ⊕ Fin (sharpFusionPreparation (κ := κ) model β formula).workspace) ⊕
    (((Fin β × SharpBIndex κ) ⊕ Fin (batchProgram child β).workspace) ⊕
      ((SharpBIndex κ × Fin model.dimension) ⊕ Fin (sharpFusionReconstruction (κ := κ) model β hβ formula).workspace))

/-- Each complete stage has one pool, including its initialization
zero. These pools are independent of the variable inputs. -/
abbrev SharpFusionPool [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)) :=
  Option (Fin (sharpFusionPreparation (κ := κ) model β formula).constantCount) ⊕
    (Option (Fin (batchProgram child β).constantCount) ⊕
      Option (Fin (sharpFusionReconstruction (κ := κ) model β hβ formula).constantCount))

/-- Fixed register equality for the three compiled stages. -/
noncomputable instance [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)) :
    DecidableEq (SharpFusionRegisters model β hβ formula child) := Classical.decEq _

/-- The preparation frame includes all its outputs and workspace. -/
def sharpFusionPreparationFrame [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ))
    (r : ((Bool × SharpBIndex κ) × Fin β) ⊕ Fin (sharpFusionPreparation (κ := κ) model β formula).workspace) :
    SharpFusionRegisters model β hβ formula child := .inl r

/-- The batch frame includes its saved results and reusable child. -/
def sharpFusionCallsFrame [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ))
    (r : (Fin β × SharpBIndex κ) ⊕ Fin (batchProgram child β).workspace) :
    SharpFusionRegisters model β hβ formula child := .inr (.inl r)

/-- The reconstruction frame is disjoint from the saved batch. -/
def sharpFusionReconstructionFrame [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ))
    (r : (SharpBIndex κ × Fin model.dimension) ⊕ Fin (sharpFusionReconstruction (κ := κ) model β hβ formula).workspace) :
    SharpFusionRegisters model β hβ formula child := .inr (.inr r)

/-- The combined shared data for all three stages. -/
noncomputable def sharpFusionConstants [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)) :
    SharpFusionPool model β hβ formula child → R :=
  Sum.elim (sharpFusionPreparation (κ := κ) model β formula).callConstants
    (Sum.elim (batchProgram child β).callConstants (sharpFusionReconstruction (κ := κ) model β hβ formula).callConstants)

/-- Preparation reads the original two represented operands. -/
def sharpFusionPreparationInputs [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ))
    (j : (Bool × SharpBIndex κ) × Fin model.dimension) :
    (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpFusionRegisters model β hβ formula child :=
  .inl (j.1.1, (j.1.2, j.2))

/-- Each batch input selects its form number, operand side, and
coordinate from the completed preparation array. -/
def sharpFusionCallsInputs [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ))
    (j : Bool × (Fin β × SharpBIndex κ)) :
    (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpFusionRegisters model β hβ formula child :=
  .inr (sharpFusionPreparationFrame model β hβ formula child (.inl ((j.1, j.2.2), j.2.1)))

/-- Reconstruction reads the saved results, transposing only their
fixed indices. This is a free address selection. -/
def sharpFusionReconstructionInputs [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ))
    (j : SharpBIndex κ × Fin β) :
    (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpFusionRegisters model β hβ formula child :=
  .inr (sharpFusionCallsFrame model β hβ formula child (.inl (j.2, j.1)))

/-- Initialized execution of all input forms. -/
noncomputable def sharpFusionPreparationCall [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension))
      (SharpFusionRegisters model β hβ formula child) (SharpFusionPool model β hβ formula child) :=
  (sharpFusionPreparation (κ := κ) model β formula).placedCall (sharpFusionPreparationInputs model β hβ formula child)
    (sharpFusionPreparationFrame model β hβ formula child) Sum.inl

/-- Initialized execution of the actual `β` child calls. -/
noncomputable def sharpFusionCallsCall [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension))
      (SharpFusionRegisters model β hβ formula child) (SharpFusionPool model β hβ formula child) :=
  (batchProgram child β).placedCall (sharpFusionCallsInputs model β hβ formula child)
    (sharpFusionCallsFrame model β hβ formula child) (fun c => .inr (.inl c))

/-- Initialized fixed reconstruction call. -/
noncomputable def sharpFusionReconstructionCall [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension))
      (SharpFusionRegisters model β hβ formula child) (SharpFusionPool model β hβ formula child) :=
  (sharpFusionReconstruction (κ := κ) model β hβ formula).placedCall (sharpFusionReconstructionInputs model β hβ formula child)
    (sharpFusionReconstructionFrame model β hβ formula child) (fun c => .inr (.inr c))

/-- The first three source rows in their execution order. -/
noncomputable def sharpFusionSchedule [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)) :
    Schedule (Bool × (SharpBIndex κ × Fin model.dimension))
      (SharpFusionRegisters model β hβ formula child) (SharpFusionPool model β hβ formula child) :=
  sharpFusionPreparationCall model β hβ formula child ++ sharpFusionCallsCall model β hβ formula child ++
    sharpFusionReconstructionCall model β hβ formula child

/-- Compile all three actual stages into one base-ring program. -/
noncomputable def sharpFusionProgramWith [Fintype κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)) :
    Program R (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpBIndex κ × Fin model.dimension) :=
  assembleProgram (Fintype.equivFin (SharpFusionRegisters model β hβ formula child))
    (Fintype.equivFin (SharpFusionPool model β hβ formula child)) (sharpFusionConstants model β hβ formula child)
    (sharpFusionSchedule model β hβ formula child)
    (fun o => .inr (sharpFusionReconstructionFrame model β hβ formula child (.inl o)))

/-- Prepared inputs, expressed as the actual preparation run. -/
noncomputable def sharpFusionPrepared [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S) (β : ℕ)
    (formula : CoefficientFormula model β) (input : Bool × (SharpBIndex κ × Fin model.dimension) → R) :
    Bool × (Fin β × SharpBIndex κ) → R :=
  fun j => (sharpFusionPreparation (κ := κ) model β formula).run (fun a => input (a.1.1, (a.1.2, a.2))) ((j.1, j.2.2), j.2.1)

/-- The actual batch result in reconstruction's address order. -/
noncomputable def sharpFusionResults [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S) (β : ℕ)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ))
    (input : Bool × (SharpBIndex κ × Fin model.dimension) → R) : SharpBIndex κ × Fin β → R :=
  fun j => (batchProgram child β).run (sharpFusionPrepared model β formula input) (j.2, j.1)

/-- The actual reconstructed output, before compiling the parent. -/
noncomputable def sharpFusionResult [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ))
    (input : Bool × (SharpBIndex κ × Fin model.dimension) → R) : SharpBIndex κ × Fin model.dimension → R :=
  (sharpFusionReconstruction (κ := κ) model β hβ formula).run (sharpFusionResults model β formula child input)

/-- The first operand's preparation is a fixed linear map, used
to certify separation inside the batch's actual multiplication prefixes. -/
def sharpFusionLeftMap (model : CoefficientModel R S) {β : ℕ} (formula : CoefficientFormula model β) :
    (SharpBIndex κ × Fin model.dimension → R) →ₗ[R] (Fin β × SharpBIndex κ → R) :=
  LinearMap.pi (fun j => (formula.left j.1).comp (LinearMap.pi (fun h => LinearMap.proj (j.2, h))))

/-- The independent corresponding fixed map on the second operand. -/
def sharpFusionRightMap (model : CoefficientModel R S) {β : ℕ} (formula : CoefficientFormula model β) :
    (SharpBIndex κ × Fin model.dimension → R) →ₗ[R] (Fin β × SharpBIndex κ → R) :=
  LinearMap.pi (fun j => (formula.right j.1).comp (LinearMap.pi (fun h => LinearMap.proj (j.2, h))))

/-- The chosen-`β_S` sharp evaluator of equation `eq:general-fusion`. -/
noncomputable def sharpFusionProgram [Fintype κ] [DecidableEq κ] (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (pivot : κ) (μ : R) (weights : κ → R) :
    Program R (Bool × (SharpBIndex κ × Fin model.dimension)) (SharpBIndex κ × Fin model.dimension) :=
  sharpFusionProgramWith model β hβ formula (sharpBProgram pivot μ weights)

namespace Statements

/-- The finite coordinate set has exactly the source's `q=2m+1`
coordinates, including the scalar coordinate between the two vectors. -/
abbrev SharpBIndexCard [Fintype κ] : Prop := Fintype.card (SharpBIndex κ) = 2 * Fintype.card κ + 1

/-- General fusion on the packed nonrecursive coordinates. The
same fixed formula works on every representative, with no freeness
assumption and no changes to the source's pairing weights. -/
abbrev SharpBGeneralFusion [Fintype κ] : Prop := ∀ (model : CoefficientModel R S) (β : ℕ)
  (formula : CoefficientFormula model β) (μ : R) (weights : κ → R)
  (x y : SharpBIndex κ × Fin model.dimension → R),
    sharpBValue (algebraMap R S μ) (fun i => algebraMap R S (weights i)) (decodeArray model x) (decodeArray model y) =
      fun o => ∑ j, sharpBValue μ weights (fun i => formula.left j (fun h => x (i, h)))
        (fun i => formula.right j (fun h => y (i, h))) o • formula.weight j

/-- All three complete calls have injective frames disjoint from
their actual input ports, including the saved internal arrays. -/
abbrev SharpFusionPlacements [Fintype κ] : Prop := ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
  (formula : CoefficientFormula model β) (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)),
    SafePlacement (sharpFusionPreparationInputs model β hβ formula child) (sharpFusionPreparationFrame model β hβ formula child) ∧
    SafePlacement (sharpFusionCallsInputs model β hβ formula child) (sharpFusionCallsFrame model β hβ formula child) ∧
    SafePlacement (sharpFusionReconstructionInputs model β hβ formula child) (sharpFusionReconstructionFrame model β hβ formula child)

/-- Actual schedule execution agrees with the three actual child
runs, even from arbitrary old writable-frame contents. -/
abbrev SharpFusionScheduleCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (formula : CoefficientFormula model β)
    (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ))
    (state : (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpFusionRegisters model β hβ formula child → R)
    (o : SharpBIndex κ × Fin model.dimension),
    Schedule.execute (sharpFusionConstants model β hβ formula child) (sharpFusionSchedule model β hβ formula child) state
      (.inr (sharpFusionReconstructionFrame model β hβ formula child (.inl o))) =
      sharpFusionResult model β hβ formula child (fun j => state (.inl j)) o

/-- Compiling the logical frames preserves that complete execution. -/
abbrev SharpFusionProgramWithCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (formula : CoefficientFormula model β)
    (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)),
    (sharpFusionProgramWith model β hβ formula child).Computes (sharpFusionResult model β hβ formula child)

/-- The input forms and reconstruction have no variable products.
Only the middle call contributes products; all four arithmetic counters
of each placed call are those of its actual complete child program. -/
abbrev SharpFusionCallCounts [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (formula : CoefficientFormula model β)
    (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)),
    (sharpFusionPreparationCall model β hβ formula child).variableProducts = 0 ∧
    (sharpFusionPreparationCall model β hβ formula child).additions =
      (2 * Fintype.card (SharpBIndex κ) * β) * (model.dimension - 1) ∧
    (sharpFusionPreparationCall model β hβ formula child).fixedScalarProducts =
      (2 * Fintype.card (SharpBIndex κ) * β) * model.dimension ∧
    (sharpFusionCallsCall model β hβ formula child).cost = β * child.cost ∧
    (sharpFusionCallsCall model β hβ formula child).variableProducts = β * child.variableProducts ∧
    (sharpFusionCallsCall model β hβ formula child).additions = β * child.additions ∧
    (sharpFusionCallsCall model β hβ formula child).fixedScalarProducts = β * child.fixedScalarProducts ∧
    (sharpFusionReconstructionCall model β hβ formula child).variableProducts = 0 ∧
    (sharpFusionReconstructionCall model β hβ formula child).additions =
      (Fintype.card (SharpBIndex κ) * model.dimension) * (β - 1) ∧
    (sharpFusionReconstructionCall model β hβ formula child).fixedScalarProducts =
      (Fintype.card (SharpBIndex κ) * model.dimension) * β

/-- Exact compiled counts of the first three source rows, with an
arbitrary actual base-ring child. These are not oracle-call costs. -/
abbrev SharpFusionProgramWithCounts [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (formula : CoefficientFormula model β)
    (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)),
    (sharpFusionProgramWith model β hβ formula child).variableProducts = β * child.variableProducts ∧
    (sharpFusionProgramWith model β hβ formula child).additions =
      (2 * Fintype.card (SharpBIndex κ) * β) * (model.dimension - 1) + β * child.additions +
        (Fintype.card (SharpBIndex κ) * model.dimension) * (β - 1) ∧
    (sharpFusionProgramWith model β hβ formula child).fixedScalarProducts =
      (2 * Fintype.card (SharpBIndex κ) * β) * model.dimension + β * child.fixedScalarProducts +
        (Fintype.card (SharpBIndex κ) * model.dimension) * β

/-- Entire auxiliary storage, including all three complete frames,
the saved results, the single reused child, and all fixed pools. -/
abbrev SharpFusionProgramWithStorage [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (formula : CoefficientFormula model β)
    (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)),
    (sharpFusionProgramWith model β hβ formula child).auxiliaryStorage = child.auxiliaryStorage +
      3 * Fintype.card (SharpBIndex κ) * β * model.dimension + 6 * Fintype.card (SharpBIndex κ) * β +
        2 * Fintype.card (SharpBIndex κ) * model.dimension + Fintype.card (SharpBIndex κ) + model.dimension + β + 6

/-- Actual preparation values are the fixed separate linear maps.
This holds on the executed preparation-call state, regardless of the
old contents of all frames. -/
abbrev SharpFusionPreparedLinear [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (formula : CoefficientFormula model β)
    (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ))
    (states : (SharpBIndex κ × Fin model.dimension → R) → (SharpBIndex κ × Fin model.dimension → R) →
      ((Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpFusionRegisters model β hβ formula child → R)),
    (∀ x y side j, states x y (.inl (side, j)) = if side then y j else x j) → ∀ x y j,
      Schedule.execute (sharpFusionConstants model β hβ formula child) (sharpFusionPreparationCall model β hβ formula child)
        (states x y) (sharpFusionCallsInputs model β hβ formula child (false, j)) = sharpFusionLeftMap model formula x j ∧
      Schedule.execute (sharpFusionConstants model β hβ formula child) (sharpFusionPreparationCall model β hβ formula child)
        (states x y) (sharpFusionCallsInputs model β hβ formula child (true, j)) = sharpFusionRightMap model formula y j

/-- The compiled composition preserves all separated products of
the actual child, by its prefixes on the prepared linear inputs. -/
abbrev SharpFusionProgramWithSeparated [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (formula : CoefficientFormula model β)
    (child : Program R (Bool × SharpBIndex κ) (SharpBIndex κ)), child.SeparatedProducts →
      (sharpFusionProgramWith model β hβ formula child).SeparatedProducts

/-- Equation `eq:general-fusion` for the decoded actual program.
The split coordinates are the source's `(u,γ,s)` and `(F,λ,G)`. -/
abbrev SharpFusionProgramCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (formula : CoefficientFormula model β)
    (pivot : κ) (μ : R) (weights : κ → R) (input : Bool × (SharpBIndex κ × Fin model.dimension) → R),
    decodeArray model ((sharpFusionProgram model β hβ formula pivot μ weights).run input) =
      sharpBValue (algebraMap R S μ) (fun i => algebraMap R S (weights i))
        (decodeArray model (fun j => input (false, j))) (decodeArray model (fun j => input (true, j)))

/-- Exact first-three-row counts in the source's work-per-call
table, together with separated products and complete storage. -/
abbrev SharpFusionProgramResources [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (formula : CoefficientFormula model β)
    (pivot : κ) (μ : R) (weights : κ → R),
    (sharpFusionProgram model β hβ formula pivot μ weights).SeparatedProducts ∧
    (sharpFusionProgram model β hβ formula pivot μ weights).variableProducts = 6 * β * Fintype.card κ ∧
    (sharpFusionProgram model β hβ formula pivot μ weights).additions =
      (2 * (2 * Fintype.card κ + 1) * β) * (model.dimension - 1) + β * (4 * Fintype.card κ - 1) +
        ((2 * Fintype.card κ + 1) * model.dimension) * (β - 1) ∧
    (sharpFusionProgram model β hβ formula pivot μ weights).fixedScalarProducts =
      (2 * (2 * Fintype.card κ + 1) * β) * model.dimension + 3 * β * Fintype.card κ +
        ((2 * Fintype.card κ + 1) * model.dimension) * β ∧
    (sharpFusionProgram model β hβ formula pivot μ weights).auxiliaryStorage =
      3 * (2 * Fintype.card κ + 1) * β * model.dimension + 6 * (2 * Fintype.card κ + 1) * β +
        2 * (2 * Fintype.card κ + 1) * model.dimension + (2 * Fintype.card κ + 1) + model.dimension + β +
          12 * Fintype.card κ + 14

/-- Proposition `prop:workspace` for this fusion stage: a constant
depending only on the fixed coefficient data bounds its full storage
by a multiple of `m`. A pivot supplies `m≥1`. -/
abbrev SharpFusionProgramStorageBound [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β) (formula : CoefficientFormula model β)
    (pivot : κ) (μ : R) (weights : κ → R),
    (sharpFusionProgram model β hβ formula pivot μ weights).auxiliaryStorage ≤
      (9 * β * model.dimension + 19 * β + 7 * model.dimension + 29) * Fintype.card κ

end Statements
end MachineProofs.CayleyDickson
