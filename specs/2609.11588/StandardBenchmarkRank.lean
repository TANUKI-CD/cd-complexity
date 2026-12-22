module

public import specs.«2609.11588».StandardBenchmark
public import specs.«2609.11588».OctonionSeparation

/-!
# Bilinear extraction from the actual standard benchmark

Source: `sources/literature/FastCD2026/paper.pdf`, proof of
Corollary 4.3, the separate-linear-factor property throughout
the complex and real recursions, and collection of the products
in full scalar-imaginary reconstruction. These prefix claims
concern the complete actual programs with the 243-operation leaf.

The rank conclusions here specialize Corollary 4.3 to the standard
real parameters. Its assertion for arbitrary nonzero real parameters
is proved separately in `ParameterizedBenchmarkRank.lean` using
parameter transport and the sign-dependent real-root argument.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic

/-- Every actual complex-kernel real product at every level
pairs separate real-linear forms of its two original operands. -/
abbrev StandardComplexKernelSeparated : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ),
  (standardComplexKernelProgram choices n).SeparatedProducts

/-- The actual one-call real root preserves the complex child's
separate factors under input interleaving and component extraction. -/
abbrev StandardRealKernelSeparated : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ),
  (standardRealKernelProgram choices n).SeparatedProducts

/-- Full actual multiplication retains separation after scalar
extraction, nonunit selection, and scalar-imaginary reconstruction. -/
abbrev StandardMultiplicationSeparated : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ),
  (standardMultiplicationProgram choices n).SeparatedProducts

/-- Corollary 4.3's stronger full real rank bound for the standard
tower, extracted from the actual counted multiplication program. -/
abbrev StandardBenchmarkRank : Prop := ∀ n : ℕ, 4 ≤ n →
  HasBilinearRankAtMost (R := ℝ) (multiply (fun _ => (-1 : ℝ)) n)
    (((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat)

/-- The standard small full-product bilinear decompositions
use at most `4,16,58` terms, with the level-one zero term omitted. -/
abbrev StandardBenchmarkSmallRanks : Prop :=
  HasBilinearRankAtMost (R := ℝ) (multiply (fun _ => (-1 : ℝ)) 1) 4 ∧
  HasBilinearRankAtMost (R := ℝ) (multiply (fun _ => (-1 : ℝ)) 2) 16 ∧
  HasBilinearRankAtMost (R := ℝ) (multiply (fun _ => (-1 : ℝ)) 3) 58

end MachineProofs.CayleyDickson.Statements
