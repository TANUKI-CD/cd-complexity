module

public import specs.«2609.11588».PackedRoot
public import specs.«2609.11588».SharpOneRoot

/-!
# The complete one-call root family in the source coordinates

Source: `sources/2609.11588/main.tex`, Corollary `cor:one-call`,
the one-call branch of `AltR_n` in Algorithm `alg:multiplication`,
Theorem `thm:arithmetic`, equation `eq:one-call-counts`, and
Proposition `prop:workspace`. Only the root uses the two recovery
maps; every lower coefficient-kernel node still uses the verified
two-call algorithm. The two root operands have coefficients in `R`.

The actual plus-only step calls the complete sharp level-`n-1`
coefficient kernel exactly once. Levels zero and one return zero,
and level two directly evaluates `B_2` over `R`. No recovery-map
hypothesis or square root is used by those direct base cases.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Fixed coefficient-kernel data and the two root recovery maps
at each top level. They may depend on the top root `ρ_n`. -/
structure PackedOneRootData (model : CoefficientModel R S) where
  kernel : PackedKernelData model
  unit : CoefficientUnit model
  projectionZero : ℕ → S →ₗ[R] R
  projectionOne : ℕ → S →ₗ[R] R

/-- Exactly the source hypotheses `π₀(r+ρ_nr')=r` and
`π₁(r+ρ_nr')=r'` at one specified top level. -/
def OneRootRecoveryAt (model : CoefficientModel R S) (data : PackedOneRootData model) (n : ℕ) : Prop :=
    (∀ r r' : R, data.projectionZero n (algebraMap R S r + data.kernel.root n * algebraMap R S r') = r) ∧
    (∀ r r' : R, data.projectionOne n (algebraMap R S r + data.kernel.root n * algebraMap R S r') = r')

/-- Uniform recovery hypotheses when a whole family of
one-call roots is desired. Direct base levels need no such maps. -/
def OneRootRecovery (model : CoefficientModel R S) (data : PackedOneRootData model) : Prop :=
  ∀ n : ℕ, 3 ≤ n → OneRootRecoveryAt model data n

/-- The actual sharp step at source level `n+1`, with one
fully expanded coefficient-kernel child at level `n`. -/
noncomputable def packedOneRootStepData (model : CoefficientModel R S) (data : PackedOneRootData model)
    (n : ℕ) (pivot : NonunitIndex n) : SharpOneRootData model (NonunitIndex n) where
  unit := data.unit
  root := data.kernel.root (n + 1)
  projectionZero := data.projectionZero (n + 1)
  projectionOne := data.projectionOne (n + 1)
  parameter := data.kernel.parameter (n + 1)
  weights := fun i => pairingWeights data.kernel.parameter n i.val
  pivot := pivot
  child := packedKernelProgram model data.kernel n

/-- The complete actual node in the original nonunit addresses. -/
noncomputable def packedOneRootNode (model : CoefficientModel R S) (data : PackedOneRootData model)
    (n : ℕ) (pivot : NonunitIndex n) : PackedRootProgram R (n + 1) :=
  packedRootRelabel data.kernel.choices n (sharpOneRootProgram model (packedOneRootStepData model data n pivot))

/-- Complete source root family, with the direct level-two base
and just one coefficient-kernel child at every higher root level. -/
noncomputable def packedOneRootProgram (model : CoefficientModel R S) (data : PackedOneRootData model) :
    (n : ℕ) → PackedRootProgram R n
  | 0 => packedRootZero 0
  | 1 => packedRootZero 1
  | 2 => packedRootRelabel data.kernel.choices 1
      (packedNonrecursiveProgram data.kernel.parameter 1 (data.kernel.choices.pivot 0))
  | n + 3 => packedOneRootNode model data (n + 2) (data.kernel.choices.pivot (n + 1))

/-- The actual two plus arrays passed to the sole lower call. -/
noncomputable def packedOneRootChildInput (model : CoefficientModel R S) (data : PackedOneRootData model)
    (n : ℕ) (pivot : NonunitIndex n) (input : Bool × NonunitIndex (n + 1) → R) :
    Bool × (NonunitIndex n × Fin model.dimension) → R :=
  sharpOneRootChildInput model (packedOneRootStepData model data n pivot)
    (packedRootReadInput data.kernel.choices n input)

/-- Decoded full-coordinate output of that single actual child. -/
noncomputable def packedOneRootChildResult (model : CoefficientModel R S) (data : PackedOneRootData model)
    (n : ℕ) (pivot : NonunitIndex n) (input : Bool × NonunitIndex (n + 1) → R) : Coordinates S n :=
  insertNonunit n (decodeArray model ((packedKernelProgram model data.kernel n).run
    (packedOneRootChildInput model data n pivot input)))

/-- The source's nonrecursive map plus the two recovered parts
of the one actual child. This is an execution value, before the
recovery identities identify it with the alternating product. -/
noncomputable def packedOneRootNodeValue (model : CoefficientModel R S) (data : PackedOneRootData model)
    (n : ℕ) (pivot : NonunitIndex n) (input : Bool × NonunitIndex (n + 1) → R) : Coordinates R (n + 1) :=
  nonrecursive data.kernel.parameter n
    (insertNonunit (n + 1) (fun i => input (false, i)))
    (insertNonunit (n + 1) (fun i => input (true, i))) +
  pair (projectCoefficients (data.projectionZero (n + 1)) n (packedOneRootChildResult model data n pivot input))
    (-projectCoefficients (data.projectionOne (n + 1)) n (packedOneRootChildResult model data n pivot input))

/-- An explicit storage constant for every root level, including
all actual saved arrays, the full child frame and all fixed pools. -/
def packedOneRootStorageConstant (model : CoefficientModel R S) (data : PackedOneRootData model) : ℕ :=
  packedKernelStorageConstant model data.kernel + 13 * model.dimension + 53

namespace Statements

/-- The split one-call value has the source's full-coordinate
nonrecursive-plus-recovery expression, including its zero unit
coordinates and the freely copied scalar `λ`. -/
abbrev PackedOneRootUnpackValue : Prop := ∀ (model : CoefficientModel R S) (n : ℕ)
  (data : SharpOneRootData model (NonunitIndex n)) (input : Bool × SharpBIndex (NonunitIndex n) → R),
  unpackSharp n (sharpOneRootValue model data input) =
    unpackSharp n (sharpBValue data.parameter data.weights (fun i => input (false, i)) (fun i => input (true, i))) +
      pair (projectCoefficients data.projectionZero n (insertNonunit n (sharpOneRootChildResult model data input)))
        (-projectCoefficients data.projectionOne n (insertNonunit n (sharpOneRootChildResult model data input)))

/-- The sole actual child receives the included source operands
`u+ρs,v+ρt`. Both are formed separately from their original operand. -/
abbrev PackedOneRootChildDecode : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model)
  (n : ℕ) (pivot : NonunitIndex n) (input : Bool × NonunitIndex (n + 1) → R) (side : Bool),
  insertNonunit n (decodeArray model (fun j => packedOneRootChildInput model data n pivot input (side, j))) =
    mapCoefficients (algebraMap R S) n (left (insertNonunit (n + 1) (fun i => input (side, i)))) +
      data.kernel.root (n + 1) • mapCoefficients (algebraMap R S) n
        (imaginaryPart (right (insertNonunit (n + 1) (fun i => input (side, i)))))

/-- Actual node execution equals the full-coordinate source
expression with its single actual lower child result. -/
abbrev PackedOneRootNodeCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model)
  (n : ℕ) (pivot : NonunitIndex n) (input : Bool × NonunitIndex (n + 1) → R),
  insertNonunit (n + 1) ((packedOneRootNode model data n pivot).run input) = packedOneRootNodeValue model data n pivot input

/-- The actual coefficient-kernel child computes the source's
alternating product on the two plus operands over `S`. -/
abbrev PackedOneRootChildCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model),
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ (n : ℕ) (pivot : NonunitIndex n) (input : Bool × NonunitIndex (n + 1) → R),
  packedOneRootChildResult model data n pivot input =
    alternating (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half) n
      (mapCoefficients (algebraMap R S) n (left (insertNonunit (n + 1) (fun i => input (false, i)))) +
        data.kernel.root (n + 1) • mapCoefficients (algebraMap R S) n
          (imaginaryPart (right (insertNonunit (n + 1) (fun i => input (false, i))))))
      (mapCoefficients (algebraMap R S) n (left (insertNonunit (n + 1) (fun i => input (true, i)))) +
        data.kernel.root (n + 1) • mapCoefficients (algebraMap R S) n
          (imaginaryPart (right (insertNonunit (n + 1) (fun i => input (true, i))))))

/-- Corollary `cor:one-call` at one top level: only that level's
recovery identities are needed, so lower parameters may be squares.
The direct levels zero, one and two need no recovery identities. -/
abbrev PackedOneRootProgramCorrectAt : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model),
  data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ n : ℕ, (3 ≤ n → OneRootRecoveryAt model data n) →
  ∀ input : Bool × NonunitIndex n → R,
  insertNonunit n ((packedOneRootProgram model data n).run input) =
    alternating data.kernel.parameter data.kernel.half n
      (insertNonunit n (fun i => input (false, i))) (insertNonunit n (fun i => input (true, i)))

/-- Proposition `prop:correctness` for a family whose top-level
recovery maps are available uniformly, including the direct bases. -/
abbrev PackedOneRootProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model),
  data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv → OneRootRecovery model data →
  ∀ (n : ℕ) (input : Bool × NonunitIndex n → R),
  insertNonunit n ((packedOneRootProgram model data n).run input) =
    alternating data.kernel.parameter data.kernel.half n
      (insertNonunit n (fun i => input (false, i))) (insertNonunit n (fun i => input (true, i)))

/-- The actual one-call root retains separation in the original
base-ring operands at every multiplication prefix. -/
abbrev PackedOneRootProgramSeparated : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model) (n : ℕ),
  (packedOneRootProgram model data n).SeparatedProducts

/-- Exact source product count, with one lower kernel subtree
and the original direct `6(2^(n-1)-1)` root products. -/
abbrev PackedOneRootProgramVariableProducts : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model)
  (n : ℕ), 2 ≤ n → ((packedOneRootProgram model data n).variableProducts : ℤ) =
    oneRootProductSum data.kernel.beta n + 6 * ((2 : ℤ) ^ (n - 1) - 1)

/-- As in Theorem `thm:arithmetic`, the one-call evaluation fits
the two-call root's global addition and fixed-product bounds. -/
abbrev PackedOneRootProgramLinearBounds : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model)
  (n : ℕ), 2 ≤ n →
  (packedOneRootProgram model data n).additions ≤ (n - 1) * arithmeticKappaA model.dimension data.kernel.beta * 2 ^ (n - 1) ∧
  (packedOneRootProgram model data n).fixedScalarProducts ≤ (n - 1) * arithmeticKappaE model.dimension data.kernel.beta * 2 ^ (n - 1)

/-- Proposition `prop:workspace` for the complete one-call root:
actual auxiliary coefficient storage is linear in the dimension. -/
abbrev PackedOneRootProgramStorage : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model) (n : ℕ),
  (packedOneRootProgram model data n).auxiliaryStorage ≤ packedOneRootStorageConstant model data * 2 ^ n

end Statements
end MachineProofs.CayleyDickson
