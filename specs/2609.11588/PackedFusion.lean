module

public import specs.«2609.11588».SharpFusion
public import specs.«2609.11588».PackedNonrecursive

/-!
# Chosen-formula fusion on the tower's nonunit coordinates

Source: `sources/2609.11588/main.tex`, equation `eq:general-fusion`
and the first three rows of the work-per-call table in Theorem
`thm:arithmetic`. The source's level is `j=n+1`, with
`m=2^n-1` and `q=2m+1`. The maps below only select coordinates or
insert zeros; they do not choose representatives of variable values.
The program specializes the proved sharp fusion schedule, using the
actual lower pairing weights of the source tower.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Equality of the finite represented output coordinates is the
ordinary componentwise equality used by the arithmetic interpreter. -/
instance (model : CoefficientModel R S) (n : ℕ) :
    DecidableEq (SharpBIndex (NonunitIndex n) × Fin model.dimension) := instDecidableEqProd

/-- The two read-only operand sides use that same componentwise
coordinate equality. These instances introduce no arithmetic data. -/
instance (model : CoefficientModel R S) (n : ℕ) :
    DecidableEq (Bool × (SharpBIndex (NonunitIndex n) × Fin model.dimension)) := instDecidableEqProd

/-- Select the `q` nonunit tower coordinates of a represented
operand. This is fixed address selection on the original arrays. -/
def packCoefficientSharp (model : CoefficientModel R S) (n : ℕ) :
    (((Fin (n + 1) → Bool) × Fin model.dimension) → R) →ₗ[R]
      ((SharpBIndex (NonunitIndex n) × Fin model.dimension) → R) :=
  LinearMap.pi (fun j => LinearMap.proj (sharpBFullIndex n j.1, j.2))

/-- Insert the nonunit coordinate arrays into a full tower array,
putting the zero representative in the whole-unit coordinate. -/
def unpackCoefficientSharp (model : CoefficientModel R S) (n : ℕ) :
    ((SharpBIndex (NonunitIndex n) × Fin model.dimension) → R) →ₗ[R]
      (((Fin (n + 1) → Bool) × Fin model.dimension) → R) :=
  LinearMap.pi (fun j => (sharpBReadIndex n j.1).elim
    (0 : (SharpBIndex (NonunitIndex n) × Fin model.dimension → R) →ₗ[R] R)
    (fun i => LinearMap.proj (i, j.2)))

/-- Actual chosen-formula program at level `j=n+1`, using the
source's parameter and precisely its nonunit lower pairing weights. -/
noncomputable def packedFusionProgram (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
    (formula : CoefficientFormula model β) (μ : ℕ → R) (n : ℕ) (pivot : NonunitIndex n) :
    Program R (Bool × (SharpBIndex (NonunitIndex n) × Fin model.dimension))
      (SharpBIndex (NonunitIndex n) × Fin model.dimension) :=
  sharpFusionProgram model β hβ formula pivot (μ (n + 1)) (fun i => pairingWeights μ n i.val)

namespace Statements

/-- Selecting nonunit coefficient coordinates commutes with
decoding, on every representative, even when generators are dependent. -/
abbrev DecodePackCoefficientSharp : Prop := ∀ (model : CoefficientModel R S) (n : ℕ)
  (input : ((Fin (n + 1) → Bool) × Fin model.dimension) → R),
    decodeArray model (packCoefficientSharp model n input) = packSharp n (decodeArray model input)

/-- Zero insertion also commutes with decoding; it does not apply
the model's possibly nonlinear representation section to any input. -/
abbrev DecodeUnpackCoefficientSharp : Prop := ∀ (model : CoefficientModel R S) (n : ℕ)
  (input : (SharpBIndex (NonunitIndex n) × Fin model.dimension) → R),
    decodeArray model (unpackCoefficientSharp model n input) = unpackSharp n (decodeArray model input)

/-- Inserting and then selecting preserves the original coordinate
representatives themselves, not only their decoded values. -/
abbrev PackUnpackCoefficientSharp : Prop := ∀ (model : CoefficientModel R S) (n : ℕ)
  (input : (SharpBIndex (NonunitIndex n) × Fin model.dimension) → R),
    packCoefficientSharp model n (unpackCoefficientSharp model n input) = input

/-- Under the source's inverse-of-two hypothesis, selecting and
inserting an imaginary input preserves its decoded tower element. -/
abbrev ImaginaryCoefficientSharp : Prop := ∀ (model : CoefficientModel R S) (half : R), half * 2 = 1 →
  ∀ (n : ℕ) (input : ((Fin (n + 1) → Bool) × Fin model.dimension) → R),
    IsImaginary (decodeArray model input) →
      decodeArray model (unpackCoefficientSharp model n (packCoefficientSharp model n input)) = decodeArray model input

/-- Actual program execution is the source's nonrecursive map in
the original tower coordinates, after decoding and zero insertion. -/
abbrev PackedFusionProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
  (formula : CoefficientFormula model β) (μ : ℕ → R) (n : ℕ) (pivot : NonunitIndex n)
  (input : Bool × (SharpBIndex (NonunitIndex n) × Fin model.dimension) → R),
    decodeArray model (unpackCoefficientSharp model n ((packedFusionProgram model β hβ formula μ n pivot).run input)) =
      nonrecursive (fun k => algebraMap R S (μ k)) n
        (decodeArray model (unpackCoefficientSharp model n (fun j => input (false, j))))
        (decodeArray model (unpackCoefficientSharp model n (fun j => input (true, j))))

/-- Exact first-three-row source counts with `m=2^n-1`, plus
separation and a linear bound for the entire auxiliary storage. -/
abbrev PackedFusionProgramResources : Prop := ∀ (model : CoefficientModel R S) (β : ℕ) (hβ : 0 < β)
  (formula : CoefficientFormula model β) (μ : ℕ → R) (n : ℕ) (pivot : NonunitIndex n),
    (packedFusionProgram model β hβ formula μ n pivot).SeparatedProducts ∧
    (packedFusionProgram model β hβ formula μ n pivot).variableProducts = 6 * β * (2 ^ n - 1) ∧
    (packedFusionProgram model β hβ formula μ n pivot).additions =
      (2 * (2 * (2 ^ n - 1) + 1) * β) * (model.dimension - 1) + β * (4 * (2 ^ n - 1) - 1) +
        ((2 * (2 ^ n - 1) + 1) * model.dimension) * (β - 1) ∧
    (packedFusionProgram model β hβ formula μ n pivot).fixedScalarProducts =
      (2 * (2 * (2 ^ n - 1) + 1) * β) * model.dimension + 3 * β * (2 ^ n - 1) +
        ((2 * (2 ^ n - 1) + 1) * model.dimension) * β ∧
    (packedFusionProgram model β hβ formula μ n pivot).auxiliaryStorage ≤
      (9 * β * model.dimension + 19 * β + 7 * model.dimension + 29) * (2 ^ n - 1)

/-- Source work-per-call table, first three rows, as a complete
existential program theorem at each `j=n+1≥2`. Decoding is the
source's map and arithmetic is counted on the emitted instructions. -/
abbrev CoefficientNonrecursiveSourceEvaluation : Prop := ∀ (model : CoefficientModel R S) (β : ℕ) (_hβ : 0 < β)
  (_formula : CoefficientFormula model β) (μ : ℕ → R) (n : ℕ), 1 ≤ n →
    ∃ p : Program R (Bool × (SharpBIndex (NonunitIndex n) × Fin model.dimension))
        (SharpBIndex (NonunitIndex n) × Fin model.dimension),
      (∀ input, decodeArray model (unpackCoefficientSharp model n (p.run input)) =
        nonrecursive (fun k => algebraMap R S (μ k)) n
          (decodeArray model (unpackCoefficientSharp model n (fun j => input (false, j))))
          (decodeArray model (unpackCoefficientSharp model n (fun j => input (true, j))))) ∧
      p.SeparatedProducts ∧ p.variableProducts = 6 * β * (2 ^ n - 1) ∧
      p.additions = (2 * (2 * (2 ^ n - 1) + 1) * β) * (model.dimension - 1) + β * (4 * (2 ^ n - 1) - 1) +
        ((2 * (2 ^ n - 1) + 1) * model.dimension) * (β - 1) ∧
      p.fixedScalarProducts = (2 * (2 * (2 ^ n - 1) + 1) * β) * model.dimension + 3 * β * (2 ^ n - 1) +
        ((2 * (2 ^ n - 1) + 1) * model.dimension) * β ∧
      p.auxiliaryStorage ≤ (9 * β * model.dimension + 19 * β + 7 * model.dimension + 29) * (2 ^ n - 1)

end Statements
end MachineProofs.CayleyDickson
