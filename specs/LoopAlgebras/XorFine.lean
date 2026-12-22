module

public import specs.LoopAlgebras.XorSchedule
public import specs.Arithmetic.FineFrames
public import specs.Arithmetic.LinearCounts

/-!
# Fine Hadamard and XOR-convolution counts for the comparisons

Source: `sources/literature/FastCD2026/paper.pdf`, p. 17,
the three transforms, coordinate products and normalization in
the Cariow–Cariowa comparison; also the actual transform and
convolution programs in the loop-algebra paper. The existing
schedules are unchanged. These statements distinguish their
additions and their actual normalization-pool scalar charges.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras.Statements

open Arithmetic
universe u

/-- Every actual Hadamard transform performs precisely `nN`
additions/subtractions and contains no fixed-product instruction. -/
abbrev HadScheduleLinearCounts : Prop := ∀ n : ℕ,
  (hadSchedule n).additions = n * 2 ^ n ∧ (hadSchedule n).fixedScalarProducts = 0

/-- The existing actual XOR schedule has `3nN` additions and
`N` normalization instructions, separate from its `N` products. -/
abbrev XorScheduleLinearCounts : Prop := ∀ n : ℕ,
  (xorSchedule n).additions = 3 * n * 2 ^ n ∧ (xorSchedule n).fixedScalarProducts = 2 ^ n

/-- Each of the `N` actual normalization instructions reads
the one stored scalar `r`; every other phase has zero fine `E`. -/
abbrev XorScheduleFineFixedProducts {R : Type u} [CommRing R] : Prop := ∀ (r : R) (n : ℕ),
  (xorSchedule n).fineFixedScalarProducts (fun _ : Fin 1 => r) = 2 ^ n * fineScalarCost r

/-- Exact counts of the complete actual XOR program with its
given normalization value, including level zero and free values. -/
abbrev XorProgramFineCounts {R : Type u} [CommRing R] : Prop := ∀ (half : R) (n : ℕ),
  (xorProgram half n).variableProducts = 2 ^ n ∧
  (xorProgram half n).additions = 3 * n * 2 ^ n ∧
  (xorProgram half n).fineFixedScalarProducts = 2 ^ n * fineScalarCost (half ^ n) ∧
  (xorProgram half n).fineCost = 3 * n * 2 ^ n + 2 ^ n + 2 ^ n * fineScalarCost (half ^ n)

/-- For a positive real tower level, normalization by `1/N`
is neither zero nor a free sign and therefore has charge one. -/
abbrev RealNormalizationFineCharge : Prop := ∀ n : ℕ, 1 ≤ n →
  fineScalarCost ((1 / 2 : ℝ) ^ n) = 1

/-- The source's real convolution counts are `(N,3nN,N)`
and fine total `3nN+2N` for every positive level. -/
abbrev RealXorFineCounts : Prop := ∀ n : ℕ, 1 ≤ n →
  (xorProgram (1 / 2 : ℝ) n).variableProducts = 2 ^ n ∧
  (xorProgram (1 / 2 : ℝ) n).additions = 3 * n * 2 ^ n ∧
  (xorProgram (1 / 2 : ℝ) n).fineFixedScalarProducts = 2 ^ n ∧
  (xorProgram (1 / 2 : ℝ) n).fineCost = 3 * n * 2 ^ n + 2 * 2 ^ n

end MachineProofs.LoopAlgebras.Statements
