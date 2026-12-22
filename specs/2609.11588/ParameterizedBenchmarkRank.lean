module

public import specs.«2609.11588».ParameterizedAlternatingRank
public import specs.«2609.11588».PackedReconstruction
public import specs.«2609.11588».SharpBilinearMaps

/-!
# Full real multiplication rank with arbitrary nonzero parameters

Source: `sources/literature/FastCD2026/paper.pdf`, Corollary 4.3,
equation (4.3), and its proof on p. 15. Scalar and imaginary
coordinate extraction are fixed linear maps. The scalar/mixed
stage contributes `3N-2` products, and the imaginary stage
contributes its already proved real alternating-product budget.
Collecting the two actual separate-product lists gives the full
real bilinear decomposition, without any restriction on the signs
of the nonzero real doubling parameters.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic
universe u
variable {R : Type u} [CommRing R]

/-- The source scalar/mixed polynomial, read and restored in
the original tower coordinates, is precisely the scalar-imaginary
reconstruction with its alternating vector omitted. -/
abbrev SharpResidualReconstructionBridge : Prop :=
  ∀ (μ : ℕ → R) (n : ℕ) (x y : Coordinates R n),
    unpackScalarVector n (sharpResidualValue (fun i : NonunitIndex n => pairingWeights μ n i.val)
      (packScalarVector n x) (packScalarVector n y)) =
    scalar n (realPart x * realPart y - pairing μ n (imaginaryPart x) (imaginaryPart y)) +
      realPart x • imaginaryPart y + realPart y • imaginaryPart x

/-- The collection argument in the proof of Corollary 4.3:
an imaginary `r`-term decomposition and the actual `3N-2`-term
scalar/mixed decomposition give full rank at most `r+3N-2`.
The inverse of two is explicit so this reconstruction statement
also applies over any commutative coefficient ring admitting it. -/
abbrev FullMultiplicationRankStep : Prop := ∀ (μ : ℕ → R) (half : R), half * 2 = 1 →
  ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ,
    HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex n → R =>
      alternating μ half n (insertNonunit n x) (insertNonunit n y)) r →
    HasBilinearRankAtMost (R := R) (multiply μ n) (r + (3 * 2 ^ n - 2))

/-- Adding the reconstruction budget to the source `U_n`
gives exactly the displayed full multiplication bound (4.3). -/
abbrev FullRankBudgetClosed : Prop := ∀ n : ℕ, 4 ≤ n →
  ((realAlternatingRankBudget n + (3 * 2 ^ n - 2) : ℕ) : ℤ) =
    (36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10

/-- Literal full-product bilinear decompositions obtained by
collecting the two component lists at every positive level. -/
abbrev ParameterizedFullBudgetRank : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → ∀ n : ℕ, 1 ≤ n →
  HasBilinearRankAtMost (R := ℝ) (multiply μ n)
    (realAlternatingRankBudget n + (3 * 2 ^ n - 2))

/-- Corollary 4.3, equation (4.3), including its separately
stated small full-product bounds `4,16,58`, for every fixed
family of nonzero real doubling parameters. -/
abbrev ParameterizedMultiplicationRanks : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  HasBilinearRankAtMost (R := ℝ) (multiply μ 1) 4 ∧
  HasBilinearRankAtMost (R := ℝ) (multiply μ 2) 16 ∧
  HasBilinearRankAtMost (R := ℝ) (multiply μ 3) 58 ∧
  ∀ n : ℕ, 4 ≤ n → HasBilinearRankAtMost (R := ℝ) (multiply μ n)
    (((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat)

end MachineProofs.CayleyDickson.Statements
