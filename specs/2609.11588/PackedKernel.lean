module

public import specs.«2609.11588».SharpKernelStep
public import specs.«2609.11588».PackedRecombination
public import specs.«2609.11588».ArithmeticBounds
public import specs.Arithmetic.Ports

/-!
# The sharp recursive kernel on nonunit coordinates

Source: `sources/2609.11588/main.tex`, Algorithm `alg:multiplication`,
Proposition `prop:correctness`, equation `eq:call-bound`, and the
call-count proof of Theorem `thm:arithmetic`.

The public arrays contain precisely the `2^n-1` nonunit coefficients.
Zero insertion is a decoding operation, not an uncharged arithmetic
subroutine. Fixed address selection connects these arrays to each
split `(u,γ,s)`. Every recursive call is expanded into an actual
instruction list; the two calls at each node share one child frame
and coefficient pool. Level two uses only the chosen-formula fused
nonrecursive evaluator. Higher nodes use all four sharp stages.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Fixed coordinate layouts and first-term accumulation pivots.
These are combinatorial construction data, not variable coefficients. -/
structure PackedKernelChoices where
  layout : PackedTowerLayout
  pivot : ∀ n : ℕ, NonunitIndex (n + 1)

/-- All fixed source data for one recursive family. Multiplication
in `S` uses the chosen `β_S`-product formula on the `d` generators.
Square-root/inverse hypotheses are needed to identify the recursive
value with the alternating product, not to emit or count its code. -/
structure PackedKernelData (model : CoefficientModel R S) where
  choices : PackedKernelChoices
  beta : ℕ
  beta_pos : 0 < beta
  formula : CoefficientFormula model beta
  parameter : ℕ → R
  half : R
  root : ℕ → S
  rootInv : ℕ → S

/-- Public source coefficient arrays, omitting the known zero
whole-unit coordinate at each level. -/
abbrev PackedKernelProgram (model : CoefficientModel R S) (n : ℕ) :=
  Program R (Bool × (NonunitIndex n × Fin model.dimension)) (NonunitIndex n × Fin model.dimension)

/-- Canonical componentwise equality of represented nonunit arrays. -/
instance (model : CoefficientModel R S) (n : ℕ) : DecidableEq (NonunitIndex n × Fin model.dimension) := instDecidableEqProd

/-- The two operand-side labels use the same coordinate equality. -/
instance (model : CoefficientModel R S) (n : ℕ) : DecidableEq (Bool × (NonunitIndex n × Fin model.dimension)) := instDecidableEqProd

/-- Free fixed input-address selection at a split level. -/
def packedKernelRead (model : CoefficientModel R S) (choices : PackedKernelChoices) (n : ℕ)
    (j : SharpBIndex (NonunitIndex n) × Fin model.dimension) : NonunitIndex (n + 1) × Fin model.dimension :=
  (choices.layout.split n j.1, j.2)

/-- Free inverse address selection for the parent's public output. -/
def packedKernelOutput (model : CoefficientModel R S) (choices : PackedKernelChoices) (n : ℕ)
    (j : NonunitIndex (n + 1) × Fin model.dimension) : SharpBIndex (NonunitIndex n) × Fin model.dimension :=
  ((choices.layout.split n).symm j.1, j.2)

/-- Actual initialized program wrapper implementing that address
selection and its output copies, with all storage counted. -/
noncomputable def packedKernelRelabel (model : CoefficientModel R S) (choices : PackedKernelChoices) (n : ℕ)
    (p : Program R (Bool × (SharpBIndex (NonunitIndex n) × Fin model.dimension))
      (SharpBIndex (NonunitIndex n) × Fin model.dimension)) : PackedKernelProgram model (n + 1) :=
  selectProgram p (packedKernelRead model choices n) (packedKernelOutput model choices n)

/-- The split read-only input array, still in base-ring representatives. -/
def packedKernelReadInput (model : CoefficientModel R S) (choices : PackedKernelChoices) (n : ℕ)
    (input : Bool × (NonunitIndex (n + 1) × Fin model.dimension) → R) :
    Bool × (SharpBIndex (NonunitIndex n) × Fin model.dimension) → R :=
  fun j => input (j.1, packedKernelRead model choices n j.2)

/-- Actual zero code for the scalar and one-dimensional imaginary
base levels. Loading zero adds no charged arithmetic. -/
noncomputable def packedKernelZero (model : CoefficientModel R S) (n : ℕ) : PackedKernelProgram model n :=
  tabulateProgram 1 (fun _ => 0) (fun _ => .constant 0)

/-- All local programs and fixed parameters at source level `n+1`.
The coefficient `half·ρ⁻¹` is the source's `(2ρ)⁻¹`. -/
noncomputable def packedKernelStepData (model : CoefficientModel R S) (data : PackedKernelData model)
    (n : ℕ) (pivot : NonunitIndex n) (child : PackedKernelProgram model n) : SharpKernelStepData model (NonunitIndex n) where
  root := data.root (n + 1)
  half := data.half
  inverseTwoRoot := algebraMap R S data.half * data.rootInv (n + 1)
  nonrecursive := packedFusionProgram model data.beta data.beta_pos data.formula data.parameter n pivot
  child := child

/-- Actual complete node, with a single reused lower child program. -/
noncomputable def packedKernelNode (model : CoefficientModel R S) (data : PackedKernelData model)
    (n : ℕ) (pivot : NonunitIndex n) (child : PackedKernelProgram model n) : PackedKernelProgram model (n + 1) :=
  packedKernelRelabel model data.choices n (sharpKernelStepProgram model (packedKernelStepData model data n pivot child))

/-- The source's complete sharp coefficient-kernel program.
Each positive recursive level expands its actual two child calls. -/
noncomputable def packedKernelProgram (model : CoefficientModel R S) (data : PackedKernelData model) :
    (n : ℕ) → PackedKernelProgram model n
  | 0 => packedKernelZero model 0
  | 1 => packedKernelZero model 1
  | 2 => packedKernelRelabel model data.choices 1
      (packedFusionProgram model data.beta data.beta_pos data.formula data.parameter 1 (data.choices.pivot 0))
  | n + 3 => packedKernelNode model data (n + 2) (data.choices.pivot (n + 1)) (packedKernelProgram model data (n + 2))

/-- The represented inputs passed to one of the two actual child
executions at this node. Both signs use the shared preparation map. -/
noncomputable def packedKernelChildInput (model : CoefficientModel R S) (data : PackedKernelData model) (n : ℕ)
    (input : Bool × (NonunitIndex (n + 1) × Fin model.dimension) → R) (sign : Bool) :
    Bool × (NonunitIndex n × Fin model.dimension) → R :=
  sharpStepPrepared model (data.root (n + 1)) (packedKernelReadInput model data.choices n input) sign

/-- The node's full-coordinate value with its two actual child
runs, written as the source's nonrecursive-plus-pair recombination.
Those runs are charged in the node's actual instruction counts. -/
noncomputable def packedKernelNodeValue (model : CoefficientModel R S) (data : PackedKernelData model)
    (n : ℕ) (child : PackedKernelProgram model n)
    (input : Bool × (NonunitIndex (n + 1) × Fin model.dimension) → R) : Coordinates S (n + 1) :=
  let x := insertNonunit (n + 1) (decodeArray model (fun j => input (false, j)))
  let y := insertNonunit (n + 1) (decodeArray model (fun j => input (true, j)))
  let zPlus := insertNonunit n (decodeArray model (child.run (packedKernelChildInput model data n input false)))
  let zMinus := insertNonunit n (decodeArray model (child.run (packedKernelChildInput model data n input true)))
  nonrecursive (fun k => algebraMap R S (data.parameter k)) n x y +
    pair ((algebraMap R S data.half) • (zPlus + zMinus))
      (-(algebraMap R S data.half * data.rootInv (n + 1)) • (zPlus - zMinus))

/-- An explicit uniform storage constant for this expanded sharp
implementation, including every local pool, saved array and wrapper.
It depends only on the fixed coefficient data, not on the level. -/
def packedKernelStorageConstant (model : CoefficientModel R S) (data : PackedKernelData model) : ℕ :=
  9 * data.beta * model.dimension + 19 * data.beta + 3 * model.dimension ^ 2 + 43 * model.dimension + 41

namespace Statements

/-- Exact layouts and nonempty accumulation pivots exist uniformly. -/
abbrev PackedKernelChoicesExist : Prop := Nonempty PackedKernelChoices

/-- Actual address-selected output decodes by the source's unpacking. -/
abbrev PackedKernelRelabelDecode : Prop := ∀ (model : CoefficientModel R S) (choices : PackedKernelChoices) (n : ℕ)
  (p : Program R (Bool × (SharpBIndex (NonunitIndex n) × Fin model.dimension)) (SharpBIndex (NonunitIndex n) × Fin model.dimension))
  (input : Bool × (NonunitIndex (n + 1) × Fin model.dimension) → R),
    insertNonunit (n + 1) (decodeArray model ((packedKernelRelabel model choices n p).run input)) =
      unpackSharp n (decodeArray model (p.run (packedKernelReadInput model choices n input)))

/-- The selected original operand decodes to the original stored
imaginary array after its known zero coordinate is inserted. -/
abbrev PackedKernelReadDecode : Prop := ∀ (model : CoefficientModel R S) (choices : PackedKernelChoices) (n : ℕ)
  (input : Bool × (NonunitIndex (n + 1) × Fin model.dimension) → R) (side : Bool),
    unpackSharp n (decodeArray model (fun j => packedKernelReadInput model choices n input (side, j))) =
      insertNonunit (n + 1) (decodeArray model (fun j => input (side, j)))

/-- Exact actual zero branches, including separate counters,
the one fixed zero, and the decoded full-array value. -/
abbrev PackedKernelZeroCorrect : Prop := ∀ (model : CoefficientModel R S) (n : ℕ),
  (packedKernelZero model n).Computes (fun _ _ => 0) ∧
  (packedKernelZero model n).variableProducts = 0 ∧ (packedKernelZero model n).additions = 0 ∧
  (packedKernelZero model n).fixedScalarProducts = 0 ∧ (packedKernelZero model n).auxiliaryStorage = 1 ∧
  ∀ input, insertNonunit n (decodeArray model ((packedKernelZero model n).run input)) = 0

/-- The actual node decodes to its source recombination with
both actual child results. No correctness hypothesis on a child
is assumed in this execution statement. -/
abbrev PackedKernelNodeDecode : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model)
  (n : ℕ) (pivot : NonunitIndex n) (child : PackedKernelProgram model n)
  (input : Bool × (NonunitIndex (n + 1) × Fin model.dimension) → R),
    insertNonunit (n + 1) (decodeArray model ((packedKernelNode model data n pivot child).run input)) =
      packedKernelNodeValue model data n child input

/-- Each actual child operand is the source's `u±ρs` or `v±ρt`,
formed solely from its corresponding original operand. -/
abbrev PackedKernelChildDecode : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model) (n : ℕ)
  (input : Bool × (NonunitIndex (n + 1) × Fin model.dimension) → R) (sign side : Bool),
    insertNonunit n (decodeArray model (fun j => packedKernelChildInput model data n input sign (side, j))) =
      left (insertNonunit (n + 1) (decodeArray model (fun j => input (side, j)))) +
        (if sign then -(data.root (n + 1)) else data.root (n + 1)) •
          imaginaryPart (right (insertNonunit (n + 1) (decodeArray model (fun j => input (side, j)))))

/-- Exact product recurrence and per-call bounds of the actual
node. The coefficient-table bound is charged outside its two children. -/
abbrev PackedKernelNodeCounts : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model)
  (n : ℕ) (pivot : NonunitIndex n) (child : PackedKernelProgram model n),
    (packedKernelNode model data n pivot child).variableProducts =
      6 * data.beta * (2 ^ n - 1) + 2 * child.variableProducts ∧
    (packedKernelNode model data n pivot child).additions ≤
      arithmeticKappaA model.dimension data.beta * 2 ^ n + 2 * child.additions ∧
    (packedKernelNode model data n pivot child).fixedScalarProducts ≤
      arithmeticKappaE model.dimension data.beta * 2 ^ n + 2 * child.fixedScalarProducts

/-- Exact node storage includes the full fused nonrecursive
program, one actual child, all local frames and all fixed pools. -/
abbrev PackedKernelNodeStorage : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model)
  (n : ℕ) (pivot : NonunitIndex n) (child : PackedKernelProgram model n),
    (packedKernelNode model data n pivot child).auxiliaryStorage =
      (packedFusionProgram model data.beta data.beta_pos data.formula data.parameter n pivot).auxiliaryStorage + child.auxiliaryStorage +
        3 * (2 ^ n - 1) * model.dimension ^ 2 + 30 * (2 ^ n - 1) * model.dimension + 6 * model.dimension + 11

/-- Only one child frame/pool survives in the storage recurrence;
the remaining node work is linear in its lower dimension. -/
abbrev PackedKernelNodeStorageBound : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model)
  (n : ℕ) (pivot : NonunitIndex n) (child : PackedKernelProgram model n),
    (packedKernelNode model data n pivot child).auxiliaryStorage ≤
      child.auxiliaryStorage + packedKernelStorageConstant model data * 2 ^ n

/-- Complete actual execution of the sharp family, decoded into
the original full-coordinate recursive algorithm on imaginary inputs. -/
abbrev PackedKernelProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model) (n : ℕ)
  (input : Bool × (NonunitIndex n × Fin model.dimension) → R),
    insertNonunit n (decodeArray model ((packedKernelProgram model data n).run input)) =
      recursiveAlternating (fun k => algebraMap R S (data.parameter k)) (algebraMap R S data.half) data.root data.rootInv n
        (insertNonunit n (decodeArray model (fun j => input (false, j))))
        (insertNonunit n (decodeArray model (fun j => input (true, j))))

/-- All actual variable products of the fully expanded sharp
kernel remain separate linear forms in its original operands. -/
abbrev PackedKernelProgramSeparated : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model) (n : ℕ),
  (packedKernelProgram model data n).SeparatedProducts

/-- Exact solution of the source's coefficient-kernel product
recurrence, including its direct level-two base case. The natural
subtraction here is `n-2` only under the explicit `n≥2` hypothesis. -/
abbrev PackedKernelProgramVariableProducts : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model)
  (n : ℕ), 2 ≤ n → (packedKernelProgram model data n).variableProducts =
    6 * data.beta * ((n - 2) * 2 ^ (n - 1) + 1)

/-- The source's `n-1` equal level budgets, now for the actual
fully expanded kernel rather than only a numerical call tree. -/
abbrev PackedKernelProgramLinearBounds : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model)
  (n : ℕ), 2 ≤ n →
    (packedKernelProgram model data n).additions ≤ (n - 1) * arithmeticKappaA model.dimension data.beta * 2 ^ (n - 1) ∧
    (packedKernelProgram model data n).fixedScalarProducts ≤ (n - 1) * arithmeticKappaE model.dimension data.beta * 2 ^ (n - 1)

/-- Proposition `prop:workspace` for this actual sharp recursive
kernel: full auxiliary coefficient storage is linear in `2^n`. -/
abbrev PackedKernelProgramStorage : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model) (n : ℕ),
  (packedKernelProgram model data n).auxiliaryStorage ≤ packedKernelStorageConstant model data * 2 ^ n

/-- The actual charged total is bounded by the sum of the three
source counters, giving the sharp kernel's quasilinear time bound. -/
abbrev PackedKernelProgramTimeBound : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model)
  (n : ℕ), 2 ≤ n → (packedKernelProgram model data n).cost ≤
    (6 * data.beta + arithmeticKappaA model.dimension data.beta + arithmeticKappaE model.dimension data.beta) * (n - 1) * 2 ^ (n - 1)

/-- Proposition `prop:correctness` for the sharp actual kernel:
under the source parameter identities its decoded execution is the
alternating product, on every represented imaginary operand. -/
abbrev PackedKernelProgramAlternating : Prop := ∀ (model : CoefficientModel R S) (data : PackedKernelData model),
  KernelParameters (fun k => algebraMap R S (data.parameter k)) (algebraMap R S data.half) data.root data.rootInv →
  ∀ (n : ℕ) (input : Bool × (NonunitIndex n × Fin model.dimension) → R),
    insertNonunit n (decodeArray model ((packedKernelProgram model data n).run input)) =
      alternating (fun k => algebraMap R S (data.parameter k)) (algebraMap R S data.half) n
        (insertNonunit n (decodeArray model (fun j => input (false, j))))
        (insertNonunit n (decodeArray model (fun j => input (true, j))))

end Statements
end MachineProofs.CayleyDickson
