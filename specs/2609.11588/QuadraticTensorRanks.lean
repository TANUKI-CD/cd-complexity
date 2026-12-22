module

public import specs.«2609.11588».QuadraticRanks
public import specs.«2609.11588».TensorRank

/-!
# Tensor-rank forms of the field bounds

Source: `sources/2609.11588/main.tex`, Section `subsec:bilinear-complexity`
(`R_R(T_(A_n))` is the usual tensor rank over a field), Corollary
`cor:field-real`, equation `eq:field-square-bound`, and Theorem
`thm:leaf-rank`. Each statement repeats a bound of `QuadraticRanks.lean`
for the actual three-factor multiplication tensor `T_(A_n)`, whose rank
`MultiplicationTensorRankIff` identifies with the linear-form bound.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic
universe u v

/-- `eq:field-square-bound` for the actual multiplication tensor. -/
abbrev SquareParameterTensorRanks (F : Type u) [Field F] : Prop :=
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → (∀ k : ℕ, 3 ≤ k → IsSquare (μ k)) →
  ∀ n : ℕ, 2 ≤ n → bilinearTensorRank (multiplicationTensor μ n) ≤
    ((3 * (n : ℤ) - 3) * 2 ^ n + 4).toNat

/-- `eq:leaf-rank-bound` for the actual multiplication tensor. -/
abbrev LeafImprovedTensorRank (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Prop :=
  ∀ (ν : F) (θ : K), ¬IsSquare ν → θ * θ = algebraMap F K ν → Module.finrank F K = 2 →
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  ∀ (ι : K) (τ ρ : ℕ → K), ι * ι = -1 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → τ k * τ k = -algebraMap F K (μ k)) →
    (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap F K (μ k)) →
  ∀ n : ℕ, 4 ≤ n → bilinearTensorRank (multiplicationTensor μ n) ≤
    ((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat

/-- `eq:leaf-rank-bound` for the actual multiplication tensor over every
finite field of odd characteristic and all nonzero parameters. -/
abbrev FiniteFieldLeafImprovedTensorRanks (F : Type u) [Field F] [Finite F] : Prop :=
  ringChar F ≠ 2 → ∀ μ : ℕ → F, (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → ∀ n : ℕ, 4 ≤ n →
    bilinearTensorRank (multiplicationTensor μ n) ≤ ((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat

/-- `eq:leaf-rank-bound` for the actual multiplication tensor over `ℝ`
and all nonzero real parameters. -/
abbrev RealLeafImprovedTensorRanks : Prop := ∀ μ : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  ∀ n : ℕ, 4 ≤ n →
    bilinearTensorRank (multiplicationTensor μ n) ≤ ((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat

end MachineProofs.CayleyDickson.Statements
