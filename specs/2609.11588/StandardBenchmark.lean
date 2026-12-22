module

public import specs.«2609.11588».StandardMultiplication

/-!
# Exact standard real benchmark evaluation

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 4.2,
equation (4.1), and the benchmark table cited in Section 5 of
`sources/2609.11588/main.tex`. With `N=2^n`, the factors
`N/8` and `N/16` in that display are written as `2^(n-3)`
and `2^(n-4)` under the stated `n≥4` hypothesis. The integer
coefficients retain the printed signed subtraction literally.

All counters are the counters of the complete actual program,
including both operands' preparation, the actual octonion leaf,
the sole root child, and full scalar-imaginary reconstruction.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic

/-- The root and full reconstruction together add `6N-8`
real products and `6N-10` real additions to the sole actual
complex child. Here its level is `k` and the full level is `k+1`. -/
abbrev StandardMultiplicationKernelOverhead : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (k : ℕ), 2 ≤ k →
    (standardMultiplicationProgram choices (k + 1)).variableProducts =
      (standardComplexKernelProgram choices k).variableProducts + (6 * 2 ^ (k + 1) - 8) ∧
    (standardMultiplicationProgram choices (k + 1)).additions =
      (standardComplexKernelProgram choices k).additions + (6 * 2 ^ (k + 1) - 10) ∧
    (standardMultiplicationProgram choices (k + 1)).fineFixedScalarProducts =
      (standardComplexKernelProgram choices k).fineFixedScalarProducts ∧
    (standardMultiplicationProgram choices (k + 1)).fineCost =
      (standardComplexKernelProgram choices k).fineCost + (12 * 2 ^ (k + 1) - 18)

/-- Proposition 4.2, equation (4.1), for every counter of the
complete actual standard real multiplication program. -/
abbrev StandardMultiplicationClosedCounts : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (n : ℕ), 4 ≤ n →
    ((standardMultiplicationProgram choices n).variableProducts : ℤ) =
      (36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10 ∧
    ((standardMultiplicationProgram choices n).additions : ℤ) =
      (76 * (n : ℤ) - 196) * 2 ^ (n - 3) + 26 ∧
    ((standardMultiplicationProgram choices n).fineFixedScalarProducts : ℤ) =
      (16 * (n : ℤ) - 53) * 2 ^ (n - 4) + 4 ∧
    ((standardMultiplicationProgram choices n).fineCost : ℤ) =
      (240 * (n : ℤ) - 583) * 2 ^ (n - 4) + 40

/-- Proposition 4.2's evaluation assertion with an actual
finite-register witness computing the literal standard product,
all four exact counts, and full linear auxiliary storage. -/
abbrev StandardBenchmarkEvaluation : Prop := ∀ n : ℕ, 4 ≤ n →
  ∃ p : Program ℝ (Bool × (Fin n → Bool)) (Fin n → Bool),
    p.Computes (fun input => multiply (fun _ => (-1 : ℝ)) n
      (fun i => input (false, i)) (fun i => input (true, i))) ∧
    (p.variableProducts : ℤ) = (36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10 ∧
    (p.additions : ℤ) = (76 * (n : ℤ) - 196) * 2 ^ (n - 3) + 26 ∧
    (p.fineFixedScalarProducts : ℤ) = (16 * (n : ℤ) - 53) * 2 ^ (n - 4) + 4 ∧
    (p.fineCost : ℤ) = (240 * (n : ℤ) - 583) * 2 ^ (n - 4) + 40 ∧
    p.auxiliaryStorage ≤ 82 * 2 ^ n

end MachineProofs.CayleyDickson.Statements
