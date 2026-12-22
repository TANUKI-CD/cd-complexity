module

public import specs.«2609.11588».SharpArithmetic

/-!
# The sharp rank corollary from the original coefficient hypotheses

Source: `sources/2609.11588/main.tex`, Corollary `thm:rank`,
equations `eq:general-rank-bound` and `eq:one-call-rank-bound`.
These statements take the original fixed unit generators, chosen
coefficient formula, square roots, inverse-of-two hypothesis and
recovery maps. The intermediate actual-program data and resource
proofs are constructed, rather than assumed as additional inputs.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Equation `eq:general-rank-bound` from exactly the original
two-call coefficient hypotheses, for the chosen `β_S` formula and
every `n ≥ 1`. -/
abbrev SharpBilinearSourceBound : Prop := ∀ (model : CoefficientModel R S) (_unit : CoefficientUnit model)
  (β : ℕ) (_hβ : 0 < β) (_formula : CoefficientFormula model β) (μ : ℕ → R) (ρ : ℕ → S) (π : S →ₗ[R] R),
  IsUnit (2 : R) → (∀ k : ℕ, 1 ≤ k → IsUnit (μ k)) →
  (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap R S (μ k)) → π 1 = 1 →
  ∀ n : ℕ, 1 ≤ n → HasBilinearRankAtMost (R := R) (multiply μ n) (generalProductBound β n).toNat

/-- Equation `eq:one-call-rank-bound` from the original one-call
hypotheses at the current top level. The direct `n=1,2` cases
require none of the recovery identities. -/
abbrev SharpOneBilinearSourceBound : Prop := ∀ (model : CoefficientModel R S) (_unit : CoefficientUnit model)
  (β : ℕ) (_hβ : 0 < β) (_formula : CoefficientFormula model β) (μ : ℕ → R) (ρ : ℕ → S)
  (π₀ π₁ : S →ₗ[R] R), IsUnit (2 : R) → (∀ k : ℕ, 1 ≤ k → IsUnit (μ k)) →
  (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap R S (μ k)) →
  ∀ n : ℕ, 1 ≤ n →
  (3 ≤ n → (∀ r r' : R, π₀ (algebraMap R S r + ρ n * algebraMap R S r') = r) ∧
    (∀ r r' : R, π₁ (algebraMap R S r + ρ n * algebraMap R S r') = r')) →
  HasBilinearRankAtMost (R := R) (multiply μ n) (oneCallProductBound β n).toNat

end MachineProofs.CayleyDickson.Statements
