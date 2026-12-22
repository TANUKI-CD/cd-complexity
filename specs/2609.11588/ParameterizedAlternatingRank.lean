module

public import specs.«2609.11588».RealRankSteps

/-!
# Uniform real alternating-product rank for arbitrary parameter signs

Source: `sources/literature/FastCD2026/paper.pdf`, Corollary 4.3,
equation (4.2) and its proof, pp. 14–15. The complex budgets are
`M₁=0,M₂=18,M_k=(36k-81)2^(k-2)+18`. The real budgets are
`C₁=0,C₂=6,C₃≤36` and `U_n=(36n-93)2^(n-3)+12` for `n≥4`.

The natural-number definitions below expand their positive-level
closed cases to avoid truncated subtraction. Their equalities
with the source's signed integer formulas are stated explicitly.
The sign-step lemmas construct actual separate-product lists, so
the numerical inequalities are applied to bilinear decompositions.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic

/-- Source complex product budgets, with its displayed closed
coefficient expanded at level `j+3`: `36(j+3)-81=36j+27`. -/
def complexAlternatingRankBudget : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 18
  | j + 3 => (36 * j + 27) * 2 ^ (j + 1) + 18

/-- Source real bounds; at level `j+4` the displayed coefficient
is `36(j+4)-93=36j+51`. The level-three bound is separately 36. -/
def realAlternatingRankBudget : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 6
  | 3 => 36
  | j + 4 => (36 * j + 51) * 2 ^ (j + 1) + 12

namespace Statements

/-- The natural complex budget is exactly the source's
signed closed formula at every stated level. -/
abbrev ComplexRankBudgetClosed : Prop := ∀ n : ℕ, 3 ≤ n →
  (complexAlternatingRankBudget n : ℤ) = (36 * (n : ℤ) - 81) * 2 ^ (n - 2) + 18

/-- The natural real budget is exactly `U_n` in equation (4.2). -/
abbrev RealRankBudgetClosed : Prop := ∀ n : ℕ, 4 ≤ n →
  (realAlternatingRankBudget n : ℤ) = (36 * (n : ℤ) - 93) * 2 ^ (n - 3) + 12

/-- One complex child plus the real nonrecursive work exactly
attains the stated uniform real budget, including levels two and three. -/
abbrev ComplexToRealRankBudget : Prop := ∀ n : ℕ, 1 ≤ n →
  6 * (2 ^ n - 1) + complexAlternatingRankBudget n = realAlternatingRankBudget (n + 1)

/-- Two real child lists and the nonrecursive contribution
fit the same uniform budget for a positive top parameter. -/
abbrev TwoRealRankBudget : Prop := ∀ n : ℕ, 1 ≤ n →
  6 * (2 ^ n - 1) + (realAlternatingRankBudget n + realAlternatingRankBudget n) ≤
    realAlternatingRankBudget (n + 1)

/-- The parameterized complex alternating product has the
source real product budget, including its zero lower levels. -/
abbrev ParameterizedComplexBudgetRank : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → ∀ n : ℕ,
  HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℂ =>
    alternating (fun k => (μ k : ℂ)) (1 / 2) n (insertNonunit n x) (insertNonunit n y))
    (complexAlternatingRankBudget n)

/-- Applying the actual one-complex-call or two-real-call
decomposition according to the top parameter's sign proves
the source uniform real alternating budget at every level. -/
abbrev ParameterizedRealBudgetRank : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → ∀ n : ℕ,
  HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℝ =>
    alternating μ (1 / 2) n (insertNonunit n x) (insertNonunit n y))
    (realAlternatingRankBudget n)

/-- Corollary 4.3, equation (4.2), and its three small real
alternating cases, for all fixed nonzero real doubling parameters. -/
abbrev ParameterizedRealAlternatingRanks : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex 1 → ℝ =>
    alternating μ (1 / 2) 1 (insertNonunit 1 x) (insertNonunit 1 y)) 0 ∧
  HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex 2 → ℝ =>
    alternating μ (1 / 2) 2 (insertNonunit 2 x) (insertNonunit 2 y)) 6 ∧
  HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex 3 → ℝ =>
    alternating μ (1 / 2) 3 (insertNonunit 3 x) (insertNonunit 3 y)) 36 ∧
  ∀ n : ℕ, 4 ≤ n → HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℝ =>
    alternating μ (1 / 2) n (insertNonunit n x) (insertNonunit n y))
    (((36 * (n : ℤ) - 93) * 2 ^ (n - 3) + 12).toNat)

end Statements
end MachineProofs.CayleyDickson
