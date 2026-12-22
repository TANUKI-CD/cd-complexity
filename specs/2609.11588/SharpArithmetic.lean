module

public import specs.«2609.11588».PreparedWeights
public import specs.«2609.11588».PackedOneMultiplication

/-!
# The source's complete sharp arithmetic bounds

Source: `sources/2609.11588/main.tex`, Theorem `thm:arithmetic`,
equations `eq:general-arithmetic-counts` and `eq:one-call-counts`,
and Proposition `prop:workspace`. The work counters include the
actual weight-preparation program, actual installation of its
output into the evaluation pool, and actual full multiplication.

Installation consists only of copies and fixed loads. Every pool
entry equal to a lower-level pairing weight is bound to a value
read from the executed top preparation, by PreparedWeights. Thus
the evaluation counts and the preparation charge refer to one
connected three-stage computation. All allocations are retained
in the conservative storage budget used here.

The printed product polynomials use signed integer subtraction.
The `A,E` bounds express the printed corrections `-4,-2` by adding
`4,2` to the left, avoiding truncated natural-number expressions.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The variable-input evaluator whose fixed pool is the result
of the source's two preceding actual preparation/install runs. -/
noncomputable def sharpPreparedMultiplication (model : CoefficientModel R S) (data : PackedRootData model) (n : ℕ) :=
  weightPreparedProgram data.kernel.parameter n (packedMultiplicationProgram model data n)

/-- The corresponding evaluator with the complete one-call root. -/
noncomputable def sharpPreparedOneMultiplication (model : CoefficientModel R S) (data : PackedOneRootData model) (n : ℕ) :=
  weightPreparedProgram data.kernel.parameter n (packedOneMultiplicationProgram model data n)

namespace Statements

/-- Equation `eq:general-arithmetic-counts` for the connected
actual preparation, installation and two-call multiplication. -/
abbrev SharpArithmeticCounts : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ), 2 ≤ n →
  (weightPreparedVariableProducts data.kernel.parameter n (packedMultiplicationProgram model data n) : ℤ) = generalProductBound data.kernel.beta n ∧
  weightPreparedAdditions data.kernel.parameter n (packedMultiplicationProgram model data n) + 4 ≤
    (arithmeticKappaA model.dimension data.kernel.beta * (n - 1) + 8) * 2 ^ (n - 1) ∧
  weightPreparedFixedProducts data.kernel.parameter n (packedMultiplicationProgram model data n) + 2 ≤
    (arithmeticKappaE model.dimension data.kernel.beta * (n - 1) + 4) * 2 ^ (n - 1)

/-- Equation `eq:one-call-counts` and the unchanged `A,E`
bounds for the connected actual one-call computation. -/
abbrev SharpOneArithmeticCounts : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model)
  (n : ℕ), 2 ≤ n →
  (weightPreparedVariableProducts data.kernel.parameter n (packedOneMultiplicationProgram model data n) : ℤ) = oneCallProductBound data.kernel.beta n ∧
  weightPreparedAdditions data.kernel.parameter n (packedOneMultiplicationProgram model data n) + 4 ≤
    (arithmeticKappaA model.dimension data.kernel.beta * (n - 1) + 8) * 2 ^ (n - 1) ∧
  weightPreparedFixedProducts data.kernel.parameter n (packedOneMultiplicationProgram model data n) + 2 ≤
    (arithmeticKappaE model.dimension data.kernel.beta * (n - 1) + 4) * 2 ^ (n - 1)

/-- Actual multiplication and separated variable products after
the executed preparation and installation of the fixed pool. -/
abbrev SharpPreparedMultiplicationCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model),
  data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ n : ℕ,
  (sharpPreparedMultiplication model data n).Computes (fun input => multiply data.kernel.parameter n
    (fun i => input (false, i)) (fun i => input (true, i))) ∧
  (sharpPreparedMultiplication model data n).SeparatedProducts

/-- The same complete correctness for the one-call computation;
only the current top recovery identities are required. -/
abbrev SharpPreparedOneMultiplicationCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model),
  data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ n : ℕ, (3 ≤ n → OneRootRecoveryAt model data n) →
  (sharpPreparedOneMultiplication model data n).Computes (fun input => multiply data.kernel.parameter n
    (fun i => input (false, i)) (fun i => input (true, i))) ∧
  (sharpPreparedOneMultiplication model data n).SeparatedProducts

/-- Full sequential coefficient storage stays linear after
retaining all preparation, installation and evaluation allocations. -/
abbrev SharpPreparedMultiplicationStorage : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model) (n : ℕ),
  weightPreparedStorage data.kernel.parameter n (packedMultiplicationProgram model data n) ≤
    (3 * packedRootStorageConstant model data + 74) * 2 ^ n

/-- The corresponding linear storage bound for the complete
one-call computation, with its full child frame counted. -/
abbrev SharpPreparedOneMultiplicationStorage : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model) (n : ℕ),
  weightPreparedStorage data.kernel.parameter n (packedOneMultiplicationProgram model data n) ≤
    (3 * packedOneRootStorageConstant model data + 74) * 2 ^ n

/-- The theorem's exact small cases after preparation and
installation: `(1,0,0)` for `n=0`, and `(4,3,2)` for `n=1`.
At level one the zero alternating vector is never added. -/
abbrev SharpPreparedSmallCounts : Prop := ∀ (μ : ℕ → R) (half : R) (choices : PackedKernelChoices), half * 2 = 1 →
  weightPreparedVariableProducts μ 0 (packedMultiplicationZero (R := R)) = 1 ∧
  weightPreparedAdditions μ 0 (packedMultiplicationZero (R := R)) = 0 ∧
  weightPreparedFixedProducts μ 0 (packedMultiplicationZero (R := R)) = 0 ∧
  weightPreparedVariableProducts μ 1 (packedMultiplicationOne μ choices) = 4 ∧
  weightPreparedAdditions μ 1 (packedMultiplicationOne μ choices) = 3 ∧
  weightPreparedFixedProducts μ 1 (packedMultiplicationOne μ choices) = 2

/-- Theorem `thm:arithmetic`, two-call construction from exactly
the source coefficient/root/unit hypotheses and chosen `β_S`
formula, with the bounds `eq:general-arithmetic-counts` for every
`n ≥ 1`. The witness is complete compiler data for the actual
programs above, not an assumed evaluator or resource certificate. -/
abbrev SharpArithmeticSourceEvaluation : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model)
  (β : ℕ) (_hβ : 0 < β) (formula : CoefficientFormula model β) (μ : ℕ → R) (ρ : ℕ → S) (π : S →ₗ[R] R),
  IsUnit (2 : R) → (∀ k : ℕ, 1 ≤ k → IsUnit (μ k)) →
  (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap R S (μ k)) → π 1 = 1 →
  ∃ data : PackedRootData model,
    data.unit = unit ∧ data.kernel.beta = β ∧ HEq data.kernel.formula formula ∧
    data.kernel.parameter = μ ∧ data.kernel.root = ρ ∧ data.projection = π ∧
    (∀ n : ℕ, (sharpPreparedMultiplication model data n).Computes (fun input => multiply μ n
      (fun i => input (false, i)) (fun i => input (true, i))) ∧ (sharpPreparedMultiplication model data n).SeparatedProducts) ∧
    (∀ n : ℕ, 1 ≤ n →
      (weightPreparedVariableProducts μ n (packedMultiplicationProgram model data n) : ℤ) = generalProductBound β n ∧
      weightPreparedAdditions μ n (packedMultiplicationProgram model data n) + 4 ≤
        (arithmeticKappaA model.dimension β * (n - 1) + 8) * 2 ^ (n - 1) ∧
      weightPreparedFixedProducts μ n (packedMultiplicationProgram model data n) + 2 ≤
        (arithmeticKappaE model.dimension β * (n - 1) + 4) * 2 ^ (n - 1)) ∧
    ∃ C_space : ℕ, ∀ n : ℕ, weightPreparedStorage μ n (packedMultiplicationProgram model data n) ≤ C_space * 2 ^ n

/-- The one-call construction from the same source algebra
hypotheses and the current top level's two recovery maps, for every
`n ≥ 1`; levels one and two use the direct base cases. The full
one-call product formula `eq:one-call-counts` and unchanged linear
bounds include its actual executed preparation and installation. -/
abbrev SharpOneArithmeticSourceEvaluation : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model)
  (β : ℕ) (_hβ : 0 < β) (formula : CoefficientFormula model β) (μ : ℕ → R) (ρ : ℕ → S)
  (π₀ π₁ : S →ₗ[R] R), IsUnit (2 : R) → (∀ k : ℕ, 1 ≤ k → IsUnit (μ k)) →
  (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap R S (μ k)) →
  ∀ n : ℕ, 1 ≤ n →
  (3 ≤ n → (∀ r r' : R, π₀ (algebraMap R S r + ρ n * algebraMap R S r') = r) ∧
    (∀ r r' : R, π₁ (algebraMap R S r + ρ n * algebraMap R S r') = r')) →
  ∃ data : PackedOneRootData model,
    data.unit = unit ∧ data.kernel.beta = β ∧ HEq data.kernel.formula formula ∧ data.kernel.parameter = μ ∧ data.kernel.root = ρ ∧
    (sharpPreparedOneMultiplication model data n).Computes (fun input => multiply μ n
      (fun i => input (false, i)) (fun i => input (true, i))) ∧
    (sharpPreparedOneMultiplication model data n).SeparatedProducts ∧
    (weightPreparedVariableProducts μ n (packedOneMultiplicationProgram model data n) : ℤ) = oneCallProductBound β n ∧
    weightPreparedAdditions μ n (packedOneMultiplicationProgram model data n) + 4 ≤
      (arithmeticKappaA model.dimension β * (n - 1) + 8) * 2 ^ (n - 1) ∧
    weightPreparedFixedProducts μ n (packedOneMultiplicationProgram model data n) + 2 ≤
      (arithmeticKappaE model.dimension β * (n - 1) + 4) * 2 ^ (n - 1)

end Statements
end MachineProofs.CayleyDickson
