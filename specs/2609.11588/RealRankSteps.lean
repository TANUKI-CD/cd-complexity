module

public import specs.«2609.11588».RankCoordinateMaps

/-!
# The explicit real one-call identity and the sign-dependent rank steps

Source: `sources/literature/FastCD2026/paper.pdf`, Corollary 2.1
and proof of Corollary 4.3, pp. 14–15. A positive top parameter
has a real square root and uses two real-input child decompositions.
A negative top parameter has a nonsquare real value, so the
complex-root recovery maps give one complex child decomposition.
All child input and output changes are fixed real-linear maps.

The one-call identity keeps the source's explicit square root and
real/imaginary coefficient projections. The two rank-step statements
expose the exact square-root, inverse,
and recovery identities. The final two construct these data from
the top parameter's sign. Other levels' parameters enter only the
given child decomposition and the fixed nonrecursive weights.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic

/-- FastCD Corollary 2.1, equation (2.3), in its literal real
coefficient specialization. The source's top level is `n+1≥3`.
Its `a=√(-μ_(n+1))` is positive, `ρ=a·I`, and the two recovery
maps are exactly coefficientwise real part and `a⁻¹` times
coefficientwise imaginary part. Only the top parameter needs
to be negative for this identity; the lower vectors are imaginary. -/
abbrev NegativeRealOneCallFormula : Prop :=
  ∀ (μ : ℕ → ℝ) (n : ℕ), 2 ≤ n → μ (n + 1) < 0 →
  ∀ (u v s t : Coordinates ℝ n) (γ δ : ℝ),
    IsImaginary u → IsImaginary v → IsImaginary s → IsImaginary t →
    let a := Real.sqrt (-μ (n + 1))
    let ρ : ℂ := (a : ℂ) * Complex.I
    let Z := alternating (fun k => (μ k : ℂ)) (1 / 2) n
      (mapCoefficients (algebraMap ℝ ℂ) n u + ρ • mapCoefficients (algebraMap ℝ ℂ) n s)
      (mapCoefficients (algebraMap ℝ ℂ) n v + ρ • mapCoefficients (algebraMap ℝ ℂ) n t)
    alternating μ (1 / 2) (n + 1) (pair u (scalar n γ + s)) (pair v (scalar n δ + t)) =
      pair
        (projectCoefficients Complex.reLm n Z + μ (n + 1) • (δ • s - γ • t))
        (scalar n (pairing μ n s v - pairing μ n t u) + δ • u - γ • v -
          a⁻¹ • projectCoefficients Complex.imLm n Z)

/-- The real two-call identity gives one `6m` nonrecursive list
plus two transformed copies of the real child product list. -/
abbrev TwoCallAlternatingRankStep : Prop :=
  ∀ (μ : ℕ → ℝ) (n : ℕ), 1 ≤ n →
  ∀ (ρ ρinv : ℝ) (r : ℕ), ρ * ρ = μ (n + 1) → ρ * ρinv = 1 →
    HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℝ =>
      alternating μ (1 / 2) n (insertNonunit n x) (insertNonunit n y)) r →
    HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex (n + 1) → ℝ =>
      alternating μ (1 / 2) (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y))
      (6 * (2 ^ n - 1) + (r + r))

/-- The source one-call identity gives one `6m` real local list
plus one transformed/recovered complex child product list. -/
abbrev OneCallAlternatingRankStep : Prop :=
  ∀ (μ : ℕ → ℝ) (n : ℕ), 1 ≤ n →
  ∀ (ρ : ℂ) (π₀ π₁ : ℂ →ₗ[ℝ] ℝ) (r : ℕ), ρ * ρ = algebraMap ℝ ℂ (μ (n + 1)) →
    (∀ a b : ℝ, π₀ (algebraMap ℝ ℂ a + ρ * algebraMap ℝ ℂ b) = a) →
    (∀ a b : ℝ, π₁ (algebraMap ℝ ℂ a + ρ * algebraMap ℝ ℂ b) = b) →
    HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℂ =>
      alternating (fun k => (μ k : ℂ)) (1 / 2) n (insertNonunit n x) (insertNonunit n y)) r →
    HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex (n + 1) → ℝ =>
      alternating μ (1 / 2) (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y))
      (6 * (2 ^ n - 1) + r)

/-- Positive top parameter: a nonzero real square root and its
inverse supply the two-call step with two real child lists. -/
abbrev PositiveParameterRankStep : Prop :=
  ∀ (μ : ℕ → ℝ) (n : ℕ), 1 ≤ n → 0 < μ (n + 1) →
  ∀ r : ℕ, HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℝ =>
    alternating μ (1 / 2) n (insertNonunit n x) (insertNonunit n y)) r →
  HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex (n + 1) → ℝ =>
    alternating μ (1 / 2) (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y))
    (6 * (2 ^ n - 1) + (r + r))

/-- Negative top parameter: nonsquareness gives the two fixed
real recovery maps for one complete complex child decomposition. -/
abbrev NegativeParameterRankStep : Prop :=
  ∀ (μ : ℕ → ℝ) (n : ℕ), 1 ≤ n → μ (n + 1) < 0 →
  ∀ r : ℕ, HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℂ =>
    alternating (fun k => (μ k : ℂ)) (1 / 2) n (insertNonunit n x) (insertNonunit n y)) r →
  HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex (n + 1) → ℝ =>
    alternating μ (1 / 2) (n + 1) (insertNonunit (n + 1) x) (insertNonunit (n + 1) y))
    (6 * (2 ^ n - 1) + r)

end MachineProofs.CayleyDickson.Statements
