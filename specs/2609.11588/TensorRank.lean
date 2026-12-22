module

public import specs.Arithmetic.BilinearTensors
public import specs.«2609.11588».Bilinear
public import specs.«2609.11588».SharpRank
public import specs.«2609.11588».SharpFields

/-!
# Rank bounds for the actual multiplication tensor

Source: `sources/2609.11588/main.tex`, Section 4.1's tensor-rank
interpretation, Corollary `thm:rank`, and Corollary `cor:field-real`.
The source's T_Aₙ is defined below in the actual three-factor tensor
product Aₙ*⊗Aₙ*⊗Aₙ, using the standard-basis structure constants.
Its numerical rank is the attained minimum of pure-tensor summands.

These statements transfer the already proved bilinear decompositions
to that literal tensor. The formulas are upper bounds and do not
assert that the complete multiplication algorithm is optimal.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u v
variable {R : Type u} [CommRing R]

/-- Section 4.1: T_Aₙ, the actual standard-basis multiplication
tensor, with the two dual input spaces and the output space as
three separate factors. Its coefficients use the actual possibly
nonassociative Cayley–Dickson product, not pointwise multiplication. -/
noncomputable def multiplicationTensor (μ : ℕ → R) (n : ℕ) :
    Arithmetic.BilinearTensor R (Coordinates R n) (Coordinates R n) (Coordinates R n) :=
  Arithmetic.coordinateBilinearTensor (multiply μ n)

namespace Statements

open Arithmetic

/-- Every upper bound on the numerical rank of T_Aₙ is exactly
the source's linear-form decomposition bound, over a commutative
ring and hence in particular over a field. -/
abbrev MultiplicationTensorRankIff : Prop := ∀ (μ : ℕ → R) (n r : ℕ),
  bilinearTensorRank (multiplicationTensor μ n) ≤ r ↔
    HasBilinearRankAtMost (R := R) (multiply μ n) r

/-- The O(N log N) bound on the actual multiplication tensor,
with the original fixed finite coefficient algebra hypotheses. -/
abbrev QuasilinearMultiplicationTensorRank (S : Type v) [CommRing S] [Algebra R S]
    [Module.Finite R S] : Prop :=
  ∀ μ : ℕ → R, IsUnit (2 : R) → (∀ k : ℕ, 1 ≤ k → IsUnit (μ k)) →
    (∃ (ρ : ℕ → S) (π : S →ₗ[R] R),
      (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap R S (μ k)) ∧ π 1 = 1) →
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      bilinearTensorRank (multiplicationTensor μ n) ≤ C * n * 2 ^ n

/-- Equation `eq:general-rank-bound`, for the actual tensor
and the original chosen coefficient formula of length β_S, for
every `n ≥ 1`. -/
abbrev SharpMultiplicationTensorSourceBound (S : Type v) [CommRing S] [Algebra R S] : Prop :=
  ∀ (model : CoefficientModel R S) (_unit : CoefficientUnit model)
    (β : ℕ) (_hβ : 0 < β) (_formula : CoefficientFormula model β)
    (μ : ℕ → R) (ρ : ℕ → S) (π : S →ₗ[R] R),
  IsUnit (2 : R) → (∀ k : ℕ, 1 ≤ k → IsUnit (μ k)) →
  (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap R S (μ k)) → π 1 = 1 →
  ∀ n : ℕ, 1 ≤ n →
    bilinearTensorRank (multiplicationTensor μ n) ≤ (generalProductBound β n).toNat

/-- Equation `eq:one-call-rank-bound`, with the same top-level
recovery conditions and direct small cases as the source. -/
abbrev SharpOneMultiplicationTensorSourceBound (S : Type v) [CommRing S] [Algebra R S] : Prop :=
  ∀ (model : CoefficientModel R S) (_unit : CoefficientUnit model)
    (β : ℕ) (_hβ : 0 < β) (_formula : CoefficientFormula model β)
    (μ : ℕ → R) (ρ : ℕ → S) (π₀ π₁ : S →ₗ[R] R),
  IsUnit (2 : R) → (∀ k : ℕ, 1 ≤ k → IsUnit (μ k)) →
  (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap R S (μ k)) →
  ∀ n : ℕ, 1 ≤ n →
  (3 ≤ n → (∀ r r' : R, π₀ (algebraMap R S r + ρ n * algebraMap R S r') = r) ∧
    (∀ r r' : R, π₁ (algebraMap R S r + ρ n * algebraMap R S r') = r')) →
  bilinearTensorRank (multiplicationTensor μ n) ≤ (oneCallProductBound β n).toNat

/-- The bounds `eq:general-rank-bound` with `β_S=3` and
`eq:field-one-call-bound` of `cor:field-real` for the actual tensor,
for every sequence of nonzero real parameters and every `n ≥ 1`. -/
abbrev RealMultiplicationTensorRanks : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  (∀ n : ℕ, 1 ≤ n → bilinearTensorRank (multiplicationTensor μ n) ≤
    ((9 * (n : ℤ) - 21) * (2 : ℤ) ^ n + 28).toNat) ∧
  (∀ n : ℕ, 1 ≤ n → bilinearTensorRank (multiplicationTensor μ n) ≤
    ((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat)

/-- The bound `eq:field-one-call-bound` for the actual tensor of
the standard real tower, including its direct levels one and two. -/
abbrev StandardRealMultiplicationTensorRank : Prop := ∀ n : ℕ, 1 ≤ n →
  bilinearTensorRank (multiplicationTensor (fun _ => (-1 : ℝ)) n) ≤
    ((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat

/-- Both bounds for the actual tensor over every finite field of
odd characteristic and every sequence of nonzero doubling parameters,
for every `n ≥ 1`. -/
abbrev FiniteFieldMultiplicationTensorRanks (F : Type u) [Field F] [Finite F] : Prop :=
  ringChar F ≠ 2 → ∀ μ : ℕ → F, (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  (∀ n : ℕ, 1 ≤ n → bilinearTensorRank (multiplicationTensor μ n) ≤
    ((9 * (n : ℤ) - 21) * (2 : ℤ) ^ n + 28).toNat) ∧
  (∀ n : ℕ, 1 ≤ n → bilinearTensorRank (multiplicationTensor μ n) ≤
    ((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat)

/-- The standard finite-field tower satisfies the tensor form of
`eq:field-one-call-bound` over every finite field of odd characteristic. -/
abbrev StandardFiniteFieldMultiplicationTensorRank (F : Type u) [Field F] [Finite F] : Prop :=
  ringChar F ≠ 2 → ∀ n : ℕ, 1 ≤ n →
    bilinearTensorRank (multiplicationTensor (fun _ => (-1 : F)) n) ≤
      ((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat

end Statements
end MachineProofs.CayleyDickson
