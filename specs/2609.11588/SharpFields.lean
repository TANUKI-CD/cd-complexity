module

public import specs.«2609.11588».PackedOneMultiplication
public import specs.«2609.11588».Fields
public import specs.«2609.11588».SharpArithmetic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sharp rank consequences over the reals and finite fields

Source: `sources/2609.11588/main.tex`, Corollary `cor:field-real`
and its proof, equations `eq:general-rank-bound` and
`eq:field-one-call-bound`. The coefficient model has exactly the
generators `1,θ`, where `θ²=ε` and `ε` is a nonsquare in the base
field, so `K=F(√ε)`. The three-product coefficient formula is actual
formula data for the already compiled sharp programs.

The bound `eq:field-one-call-bound` holds for every choice of nonzero
parameters. Its proof, in `QuadraticRanks.lean`, uses the one-call
root at the levels `k ≥ 3` where `μ_k` is a nonsquare in `F` (that is,
`ρ_k ∉ F`) and the branch `ρ_k ∈ R` at the other levels.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic
universe u v

/-- The source's quadratic basis supplies an actual dimension-two
coefficient model containing the unit and a three-product formula.
Spanning follows from the nonsquare independence and degree two. -/
abbrev QuadraticCoefficientModelExists (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    [Module.Finite F K] : Prop :=
  ∀ (ε : F) (θ : K), ¬IsSquare ε → θ * θ = algebraMap F K ε → Module.finrank F K = 2 →
  ∃ model : CoefficientModel F K, model.dimension = 2 ∧ Nonempty (CoefficientUnit model) ∧
    Nonempty (CoefficientFormula model 3)

/-- The two explicit rank consequences in `cor:field-real` for
a quadratic extension `K=F(√ε)`: `eq:general-rank-bound` with
`β_S=3` and `eq:field-one-call-bound`, each for every `n ≥ 1`. All
doubling parameters are nonzero; their roots lie in this one fixed
coefficient field, independent of the tower level. -/
abbrev QuadraticExtensionSharpRanks (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    [Module.Finite F K] : Prop :=
  ∀ (ε : F) (θ : K), ¬IsSquare ε → θ * θ = algebraMap F K ε → Module.finrank F K = 2 →
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  (∃ ρ : ℕ → K, ∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap F K (μ k)) →
  (∀ n : ℕ, 1 ≤ n → HasBilinearRankAtMost (R := F) (multiply μ n)
    (((9 * (n : ℤ) - 21) * (2 : ℤ) ^ n + 28).toNat)) ∧
  (∀ n : ℕ, 1 ≤ n → HasBilinearRankAtMost (R := F) (multiply μ n)
    (((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat))

/-- The first assertion of the second paragraph of `cor:field-real`:
for a quadratic extension `K=F(√ε)` the bounds of Theorem
`thm:arithmetic` hold with `d=2` and `β_S=3`. The actual programs are
built from a coefficient model with the two generators `1,√ε` and the
three-product formula, and their counts include the executed weight
preparation, as in `SharpArithmeticSourceEvaluation`. -/
abbrev QuadraticExtensionArithmeticBounds (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] [Module.Finite F K] : Prop :=
  ∀ (ε : F) (θ : K), ¬IsSquare ε → θ * θ = algebraMap F K ε → Module.finrank F K = 2 →
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  ∀ ρ : ℕ → K, (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap F K (μ k)) →
  ∃ (model : CoefficientModel F K) (data : PackedRootData model),
    model.dimension = 2 ∧ data.kernel.beta = 3 ∧ data.kernel.parameter = μ ∧
    (∀ n : ℕ, (sharpPreparedMultiplication model data n).Computes (fun input => multiply μ n
      (fun i => input (false, i)) (fun i => input (true, i))) ∧
      (sharpPreparedMultiplication model data n).SeparatedProducts) ∧
    ∀ n : ℕ, 1 ≤ n →
      (weightPreparedVariableProducts μ n (packedMultiplicationProgram model data n) : ℤ) =
        generalProductBound 3 n ∧
      weightPreparedAdditions μ n (packedMultiplicationProgram model data n) + 4 ≤
        (arithmeticKappaA 2 3 * (n - 1) + 8) * 2 ^ (n - 1) ∧
      weightPreparedFixedProducts μ n (packedMultiplicationProgram model data n) + 2 ≤
        (arithmeticKappaE 2 3 * (n - 1) + 4) * 2 ^ (n - 1)

/-- Corollary `cor:field-real` over `ℝ` with `K=ℂ=ℝ(√-1)`: every
sequence of nonzero real parameters satisfies `eq:general-rank-bound`
with `β_S=3` and `eq:field-one-call-bound`, for every `n ≥ 1`. -/
abbrev RealTowerSharpRanks : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  (∀ n : ℕ, 1 ≤ n → HasBilinearRankAtMost (R := ℝ) (multiply μ n)
    (((9 * (n : ℤ) - 21) * (2 : ℤ) ^ n + 28).toNat)) ∧
  (∀ n : ℕ, 1 ≤ n → HasBilinearRankAtMost (R := ℝ) (multiply μ n)
    (((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat))

/-- The standard real tower, all `μ_k=-1`, satisfies
`eq:field-one-call-bound` at every level, including `n=1,2`. -/
abbrev StandardRealSharpRank : Prop := ∀ n : ℕ, 1 ≤ n →
  HasBilinearRankAtMost (R := ℝ) (multiply (fun _ => (-1 : ℝ)) n)
    (((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat)

/-- Both rank formulas of `cor:field-real` over every finite
field `F_q` of odd characteristic, with `K=F_(q²)`, for every
sequence of nonzero parameters and every `n ≥ 1`. -/
abbrev FiniteFieldTowerSharpRanks (F : Type u) [Field F] [Finite F] : Prop :=
  ringChar F ≠ 2 → ∀ μ : ℕ → F, (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  (∀ n : ℕ, 1 ≤ n → HasBilinearRankAtMost (R := F) (multiply μ n)
    (((9 * (n : ℤ) - 21) * (2 : ℤ) ^ n + 28).toNat)) ∧
  (∀ n : ℕ, 1 ≤ n → HasBilinearRankAtMost (R := F) (multiply μ n)
    (((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat))

/-- `eq:field-one-call-bound` for the standard finite-field tower,
all `μ_k=-1`, over every finite field of odd characteristic. -/
abbrev StandardFiniteFieldSharpRank (F : Type u) [Field F] [Finite F] : Prop :=
  ringChar F ≠ 2 → ∀ n : ℕ, 1 ≤ n →
  HasBilinearRankAtMost (R := F) (multiply (fun _ => (-1 : F)) n)
    (((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat)

end MachineProofs.CayleyDickson.Statements
