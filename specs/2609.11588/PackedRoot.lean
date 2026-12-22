module

public import specs.«2609.11588».PackedKernel
public import specs.«2609.11588».SharpRootStep
public import specs.«2609.11588».Coefficients

/-!
# The optimized root on the original base-ring operands

Source: `sources/2609.11588/main.tex`, `AltR_n` in Algorithm
`alg:multiplication`, Proposition `prop:correctness`, equations
`eq:root-bound` and `eq:general-arithmetic-counts`, and Proposition
`prop:workspace`. The public arrays contain exactly `2^n-1`
nonunit coefficients in `R`. A level-two root runs only `B_2`
over `R`. A higher root runs `B_n` once over `R`, two actual
calls of the sharp coefficient kernel, and the vector projections.
The scalar output of `B_n` is copied in its unit representation.

The coordinate commutation statements below justify scalar
extension and recovery through the source's omitted-zero layout.
They assert equalities of values, without adding arithmetic to
the actual counted program.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Fixed source data for the optimized root. The coefficient
kernel data include the chosen `β_S` formula and lower parameters.
The designated unit generator implements the source's `ζ₁=1`. -/
structure PackedRootData (model : CoefficientModel R S) where
  kernel : PackedKernelData model
  unit : CoefficientUnit model
  projection : S →ₗ[R] R
  projection_one : projection 1 = 1

/-- Original root input and output coefficients, without the
known zero whole-unit entry. -/
abbrev PackedRootProgram (R : Type u) (n : ℕ) :=
  Program R (Bool × NonunitIndex n) (NonunitIndex n)

/-- Read the split source coordinates by their fixed addresses. -/
def packedRootReadInput (choices : PackedKernelChoices) (n : ℕ)
    (input : Bool × NonunitIndex (n + 1) → R) : Bool × SharpBIndex (NonunitIndex n) → R :=
  fun j => input (j.1, choices.layout.split n j.2)

/-- Actual initialized address-selection wrapper for the root. -/
noncomputable def packedRootRelabel (choices : PackedKernelChoices) (n : ℕ)
    (p : Program R (Bool × SharpBIndex (NonunitIndex n)) (SharpBIndex (NonunitIndex n))) : PackedRootProgram R (n + 1) :=
  selectProgram p (choices.layout.split n) (choices.layout.split n).symm

/-- The scalar and one-dimensional imaginary root values vanish.
This actual program only loads its shared fixed zero. -/
noncomputable def packedRootZero (n : ℕ) : PackedRootProgram R n :=
  tabulateProgram 1 (fun _ => 0) (fun _ => .constant 0)

/-- Source level `n+1`: one direct `B` and the two actual sharp
level-`n` coefficient-kernel calls. The same child frame is reused. -/
noncomputable def packedRootStepData (model : CoefficientModel R S) (data : PackedRootData model)
    (n : ℕ) (pivot : NonunitIndex n) : SharpRootStepData model (NonunitIndex n) where
  unit := data.unit
  projection := data.projection
  projection_one := data.projection_one
  root := data.kernel.root (n + 1)
  half := data.kernel.half
  inverseTwoRoot := algebraMap R S data.kernel.half * data.kernel.rootInv (n + 1)
  parameter := data.kernel.parameter (n + 1)
  weights := fun i => pairingWeights data.kernel.parameter n i.val
  pivot := pivot
  child := packedKernelProgram model data.kernel n

/-- The complete actual optimized node, including its fixed
address wrapper and final copies into the original nonunit layout. -/
noncomputable def packedRootNode (model : CoefficientModel R S) (data : PackedRootData model)
    (n : ℕ) (pivot : NonunitIndex n) : PackedRootProgram R (n + 1) :=
  packedRootRelabel data.kernel.choices n (sharpRootStepProgram model (packedRootStepData model data n pivot))

/-- The complete actual two-call root family. At level two
neither coefficient-kernel calls nor projections are evaluated. -/
noncomputable def packedRootProgram (model : CoefficientModel R S) (data : PackedRootData model) :
    (n : ℕ) → PackedRootProgram R n
  | 0 => packedRootZero 0
  | 1 => packedRootZero 1
  | 2 => packedRootRelabel data.kernel.choices 1
      (packedNonrecursiveProgram data.kernel.parameter 1 (data.kernel.choices.pivot 0))
  | n + 3 => packedRootNode model data (n + 2) (data.kernel.choices.pivot (n + 1))

/-- The actual included and prepared operand array passed to
one lower coefficient-kernel execution at the root. -/
noncomputable def packedRootChildInput (model : CoefficientModel R S) (data : PackedRootData model)
    (n : ℕ) (pivot : NonunitIndex n) (input : Bool × NonunitIndex (n + 1) → R) (sign : Bool) :
    Bool × (NonunitIndex n × Fin model.dimension) → R :=
  sharpRootChildInput model (packedRootStepData model data n pivot)
    (packedRootReadInput data.kernel.choices n input) sign

/-- Full-coordinate source value before the root projection,
with both actual lower child executions displayed explicitly. -/
noncomputable def packedRootNodeValue (model : CoefficientModel R S) (data : PackedRootData model)
    (n : ℕ) (pivot : NonunitIndex n) (input : Bool × NonunitIndex (n + 1) → R) : Coordinates S (n + 1) :=
  let x := mapCoefficients (algebraMap R S) (n + 1) (insertNonunit (n + 1) (fun i => input (false, i)))
  let y := mapCoefficients (algebraMap R S) (n + 1) (insertNonunit (n + 1) (fun i => input (true, i)))
  let zp := insertNonunit n (decodeArray model ((packedKernelProgram model data.kernel n).run
    (packedRootChildInput model data n pivot input false)))
  let zm := insertNonunit n (decodeArray model ((packedKernelProgram model data.kernel n).run
    (packedRootChildInput model data n pivot input true)))
  nonrecursive (fun k => algebraMap R S (data.kernel.parameter k)) n x y +
    pair ((algebraMap R S data.kernel.half) • (zp + zm))
      (-(algebraMap R S data.kernel.half * data.kernel.rootInv (n + 1)) • (zp - zm))

/-- One explicit uniform constant counting the root's complete
coefficient storage, including the actual reused sharp child. -/
def packedRootStorageConstant (model : CoefficientModel R S) (data : PackedRootData model) : ℕ :=
  packedKernelStorageConstant model data.kernel + 3 * model.dimension ^ 2 + 51 * model.dimension + 61

namespace Statements

/-- Scalar inclusion commutes with insertion of the omitted
zero unit entry in the source's nonunit arrays. -/
abbrev MapInsertNonunit : Prop := ∀ (f : R →+* S) (n : ℕ) (x : NonunitIndex n → R),
  mapCoefficients f n (insertNonunit n x) = insertNonunit n (fun i => f (x i))

/-- Fixed linear recovery commutes with the same zero insertion. -/
abbrev ProjectInsertNonunit : Prop := ∀ (π : S →ₗ[R] R) (n : ℕ) (x : NonunitIndex n → S),
  projectCoefficients π n (insertNonunit n x) = insertNonunit n (fun i => π (x i))

/-- Scalar inclusion commutes with the split coordinate layout. -/
abbrev MapUnpackSharp : Prop := ∀ (f : R →+* S) (n : ℕ) (x : SharpBIndex (NonunitIndex n) → R),
  mapCoefficients f (n + 1) (unpackSharp n x) = unpackSharp n (fun i => f (x i))

/-- Fixed linear recovery also commutes with this layout. -/
abbrev ProjectUnpackSharp : Prop := ∀ (π : S →ₗ[R] R) (n : ℕ) (x : SharpBIndex (NonunitIndex n) → S),
  projectCoefficients π (n + 1) (unpackSharp n x) = unpackSharp n (fun i => π (x i))

/-- Equation `eq:nonrecursive-map` has base-ring structure
constants, so it commutes with scalar extension. -/
abbrev MapNonrecursive : Prop := ∀ (f : R →+* S) (μ : ℕ → R) (n : ℕ) (x y : Coordinates R (n + 1)),
  mapCoefficients f (n + 1) (nonrecursive μ n x y) =
    nonrecursive (fun k => f (μ k)) n (mapCoefficients f (n + 1) x) (mapCoefficients f (n + 1) y)

/-- Actual root address-selection execution with inserted zero. -/
abbrev PackedRootRelabelCorrect : Prop := ∀ (choices : PackedKernelChoices) (n : ℕ)
  (p : Program R (Bool × SharpBIndex (NonunitIndex n)) (SharpBIndex (NonunitIndex n)))
  (input : Bool × NonunitIndex (n + 1) → R),
  insertNonunit (n + 1) ((packedRootRelabel choices n p).run input) =
    unpackSharp n (p.run (packedRootReadInput choices n input))

/-- Splitting the stored root operand recovers its original
full-coordinate imaginary array after zero insertion. -/
abbrev PackedRootReadCorrect : Prop := ∀ (choices : PackedKernelChoices) (n : ℕ)
  (input : Bool × NonunitIndex (n + 1) → R) (side : Bool),
  unpackSharp n (fun j => packedRootReadInput choices n input (side, j)) =
    insertNonunit (n + 1) (fun i => input (side, i))

/-- All zero branches are actual free load programs with one
fixed coefficient and the full inserted zero result. -/
abbrev PackedRootZeroCorrect : Prop := ∀ n : ℕ,
  (packedRootZero (R := R) n).Computes (fun _ _ => 0) ∧
  (packedRootZero (R := R) n).variableProducts = 0 ∧ (packedRootZero (R := R) n).additions = 0 ∧
  (packedRootZero (R := R) n).fixedScalarProducts = 0 ∧ (packedRootZero (R := R) n).auxiliaryStorage = 1 ∧
  ∀ input, insertNonunit n ((packedRootZero (R := R) n).run input) = 0

/-- The included split original operand decodes exactly to its
coefficientwise scalar extension, in the source's full coordinates. -/
abbrev PackedRootIncludedDecode : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ) (pivot : NonunitIndex n) (input : Bool × NonunitIndex (n + 1) → R) (side : Bool),
  unpackSharp n (decodeArray model (fun j => sharpRootIncluded model (packedRootStepData model data n pivot)
    (packedRootReadInput data.kernel.choices n input) (side, j))) =
      mapCoefficients (algebraMap R S) (n + 1) (insertNonunit (n + 1) (fun i => input (side, i)))

/-- The root's actual child operands decode to `u±ρs,v±ρt`
after inclusion of the original `R` coefficients. -/
abbrev PackedRootChildDecode : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ) (pivot : NonunitIndex n) (input : Bool × NonunitIndex (n + 1) → R) (sign side : Bool),
  insertNonunit n (decodeArray model (fun j => packedRootChildInput model data n pivot input sign (side, j))) =
    left (mapCoefficients (algebraMap R S) (n + 1) (insertNonunit (n + 1) (fun i => input (side, i)))) +
      (if sign then -(data.kernel.root (n + 1)) else data.kernel.root (n + 1)) •
        imaginaryPart (right (mapCoefficients (algebraMap R S) (n + 1)
          (insertNonunit (n + 1) (fun i => input (side, i)))))

/-- Actual root execution is its projected source recombination,
with both lower calls charged and executed by the program itself. -/
abbrev PackedRootNodeCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ) (pivot : NonunitIndex n) (input : Bool × NonunitIndex (n + 1) → R),
  insertNonunit (n + 1) ((packedRootNode model data n pivot).run input) =
    projectCoefficients data.projection (n + 1) (packedRootNodeValue model data n pivot input)

/-- Proposition `prop:correctness` for the complete optimized
root on arbitrary stored imaginary operands over `R`. -/
abbrev PackedRootProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model),
  data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ (n : ℕ) (input : Bool × NonunitIndex n → R),
  insertNonunit n ((packedRootProgram model data n).run input) =
    alternating data.kernel.parameter data.kernel.half n
      (insertNonunit n (fun i => input (false, i))) (insertNonunit n (fun i => input (true, i)))

/-- Every actual root product remains separated in the two
original base-ring operands, including the direct base cases. -/
abbrev PackedRootProgramSeparated : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model) (n : ℕ),
  (packedRootProgram model data n).SeparatedProducts

/-- Exact root product count from the actual coefficient-kernel
family and the single direct `B_n`. The sum has the source's
signed closed formula, including its empty value at `n=2`. -/
abbrev PackedRootProgramVariableProducts : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ), 2 ≤ n → ((packedRootProgram model data n).variableProducts : ℤ) =
    twoRootProductSum data.kernel.beta n + 6 * ((2 : ℤ) ^ (n - 1) - 1)

/-- The source's `n-1` linear level budgets for the actual root,
including both expanded sharp kernel subtrees. -/
abbrev PackedRootProgramLinearBounds : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ), 2 ≤ n →
  (packedRootProgram model data n).additions ≤ (n - 1) * arithmeticKappaA model.dimension data.kernel.beta * 2 ^ (n - 1) ∧
  (packedRootProgram model data n).fixedScalarProducts ≤ (n - 1) * arithmeticKappaE model.dimension data.kernel.beta * 2 ^ (n - 1)

/-- Complete optimized root storage is linear in the dimension,
including the input-inclusion frame, all constants, and child reuse. -/
abbrev PackedRootProgramStorage : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model) (n : ℕ),
  (packedRootProgram model data n).auxiliaryStorage ≤ packedRootStorageConstant model data * 2 ^ n

end Statements
end MachineProofs.CayleyDickson
