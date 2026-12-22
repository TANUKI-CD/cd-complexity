module

public import specs.«2609.11588».CariowFinal
public import specs.LoopAlgebras.XorFine
public import specs.Arithmetic.FineJoins

/-!
# Complete actual Cariow–Cariowa comparison schedule

Source: `sources/literature/FastCD2026/paper.pdf`, pp. 16–17,
recovery of Cariow and Cariowa (2015, p. 38) under the note's
fine arithmetic convention. The complete program executes the
verified Hadamard convolution and every sparse correction,
then doubles, subtracts and signs the active outputs. No
transform, correction sum, normalization or power-of-two
scaling is treated as an uncharged evaluation oracle.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

/-- The complete comparison program: save both independently
computed arrays, then run the actual correction finalizer. -/
noncomputable def cariowMultiplicationProgram (half : R) (n : ℕ) : Program R (Bool × Index n) (Index n) :=
  composeProgram (joinProgram (xorProgram half n) (cariowCorrectionProgram n)) (cariowFinalProgram n)

namespace Statements

/-- The complete actual schedule computes the original
standard Cayley–Dickson multiplication over any commutative
coefficient ring with the stated inverse of two. -/
abbrev CariowMultiplicationProgramCorrect : Prop := ∀ half : R, half * 2 = 1 → ∀ n : ℕ,
  (cariowMultiplicationProgram half n).Computes (fun input =>
    multiply (fun _ => (-1 : R)) n (fun i => input (false, i)) (fun i => input (true, i)))

/-- Exact complete real counts in terms of the actual finite
correction and active-output sets. The bound includes all
shared constants, transforms, saved results and call frames. -/
abbrev CariowMultiplicationProgramCounts : Prop := ∀ n : ℕ, 1 ≤ n →
  (cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts = 2 ^ n + Fintype.card (CariowCorrectionTerm n) ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) n).additions = 3 * n * 2 ^ n + Fintype.card (CariowCorrectionTerm n) ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) n).fineFixedScalarProducts = 2 ^ n + cariowActiveCount n ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) n).fineCost =
    3 * n * 2 ^ n + 2 * 2 ^ n + 2 * Fintype.card (CariowCorrectionTerm n) + cariowActiveCount n ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) n).auxiliaryStorage ≤
    Fintype.card (CariowCorrectionTerm n) + 19 * 2 ^ n + 12

/-- The source product-count simplification, valid already
in dimension two: `N+D=N(N-1)/2+2`. -/
abbrev CariowProductBudgetClosed : Prop := ∀ n : ℕ, 1 ≤ n →
  2 ^ n + Fintype.card (CariowCorrectionTerm n) = (2 ^ n * (2 ^ n - 1)) / 2 + 2

/-- The source's complete real comparison counts in dimensions
at least four. `D` is displayed as `1+(N-1)(N/2-1)`, already
proved equal to `(N(N-3)+4)/2` in signed arithmetic. -/
abbrev CariowBenchmarkCounts : Prop := ∀ n : ℕ, 2 ≤ n →
  (cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts = (2 ^ n * (2 ^ n - 1)) / 2 + 2 ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) n).additions =
    3 * n * 2 ^ n + (1 + (2 ^ n - 1) * (2 ^ (n - 1) - 1)) ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) n).fineFixedScalarProducts = 2 * 2 ^ n ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) n).fineCost =
    3 * n * 2 ^ n + 3 * 2 ^ n + 2 * (1 + (2 ^ n - 1) * (2 ^ (n - 1) - 1))

/-- The exceptional source dimension-two counts are exactly
`(M,A,E)=(3,7,3)`, hence fine total thirteen. -/
abbrev CariowBenchmarkSmallCounts : Prop :=
  (cariowMultiplicationProgram (1 / 2 : ℝ) 1).variableProducts = 3 ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) 1).additions = 7 ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) 1).fineFixedScalarProducts = 3 ∧
  (cariowMultiplicationProgram (1 / 2 : ℝ) 1).fineCost = 13

end Statements
end MachineProofs.CayleyDickson
