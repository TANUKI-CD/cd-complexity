module

public import specs.«2609.11588».StandardRealKernel
public import specs.«2609.11588».StandardReconstructionFine
public import specs.«2609.11588».PackedMultiplication

/-!
# Complete standard real benchmark multiplication programs

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 4.2,
the real root, reconstruction and small-dimensional cases.
The actual one-call real alternating root is executed before
the actual scalar-imaginary reconstruction. Both full child
frames and their fixed pools are retained in the storage count.

The standard pairing weights are one. All charged fixed products
therefore come from actual halvings inside the complex child.
Level one omits the zero alternating vector; its two additions
and four products are exactly the displayed direct formula.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic

/-- Complete actual standard real multiplication in the full
original tower basis, including the optimized small cases. -/
noncomputable def standardMultiplicationProgram (choices : StandardComplexKernelChoices) :
    (n : ℕ) → Program ℝ (Bool × (Fin n → Bool)) (Fin n → Bool)
  | 0 => packedMultiplicationZero
  | 1 => selectProgram (sharpResidualProgram (R := ℝ) (choices.tower.pivot 0) (fun _ => 1))
      (scalarVectorFullIndex 1) (scalarVectorReadIndex 1)
  | n + 2 => selectProgram
      (sharpMultiplicationProgram (choices.tower.pivot (n + 1)) (fun _ => 1)
        (standardRealKernelProgram choices (n + 2)))
      (scalarVectorFullIndex (n + 2)) (scalarVectorReadIndex (n + 2))

namespace Statements

/-- The complete actual standard program computes the original
Cayley–Dickson product on every pair of full real input arrays. -/
abbrev StandardMultiplicationCorrect : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ),
  (standardMultiplicationProgram choices n).Computes (fun input => multiply (fun _ => (-1 : ℝ)) n
    (fun i => input (false, i)) (fun i => input (true, i)))

/-- Exact reconstruction overhead on the actual real root.
The original source counts are `3N-2` products and `3N-3`
additions; only the complex child's fixed products remain charged. -/
abbrev StandardMultiplicationOverhead : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ), 2 ≤ n →
  (standardMultiplicationProgram choices n).variableProducts =
    (standardRealKernelProgram choices n).variableProducts + (3 * 2 ^ n - 2) ∧
  (standardMultiplicationProgram choices n).additions =
    (standardRealKernelProgram choices n).additions + (3 * 2 ^ n - 3) ∧
  (standardMultiplicationProgram choices n).fineFixedScalarProducts =
    (standardRealKernelProgram choices n).fineFixedScalarProducts ∧
  (standardMultiplicationProgram choices n).fineCost =
    (standardRealKernelProgram choices n).fineCost + 6 * (2 ^ n - 1) + 1 ∧
  (standardMultiplicationProgram choices n).auxiliaryStorage =
    (standardRealKernelProgram choices n).auxiliaryStorage + 10 * (2 ^ n - 1) + 12

/-- Proposition 4.2's exact full small-dimensional arithmetic:
`(4,2,0)`, `(16,12,0)`, and `(58,62,0)` at levels one,
two and three. Fine totals and complete storage are also recorded. -/
abbrev StandardMultiplicationSmallCounts : Prop := ∀ choices : StandardComplexKernelChoices,
  (standardMultiplicationProgram choices 1).variableProducts = 4 ∧
  (standardMultiplicationProgram choices 1).additions = 2 ∧
  (standardMultiplicationProgram choices 1).fineFixedScalarProducts = 0 ∧
  (standardMultiplicationProgram choices 1).fineCost = 6 ∧
  (standardMultiplicationProgram choices 1).auxiliaryStorage = 15 ∧
  (standardMultiplicationProgram choices 2).variableProducts = 16 ∧
  (standardMultiplicationProgram choices 2).additions = 12 ∧
  (standardMultiplicationProgram choices 2).fineFixedScalarProducts = 0 ∧
  (standardMultiplicationProgram choices 2).fineCost = 28 ∧
  (standardMultiplicationProgram choices 2).auxiliaryStorage = 66 ∧
  (standardMultiplicationProgram choices 3).variableProducts = 58 ∧
  (standardMultiplicationProgram choices 3).additions = 62 ∧
  (standardMultiplicationProgram choices 3).fineFixedScalarProducts = 0 ∧
  (standardMultiplicationProgram choices 3).fineCost = 120 ∧
  (standardMultiplicationProgram choices 3).auxiliaryStorage = 293

/-- Full coefficient storage, including the one complete complex
child, all original-basis wrappers, pools, and retained outputs, is linear. -/
abbrev StandardMultiplicationStorage : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ),
  (standardMultiplicationProgram choices n).auxiliaryStorage ≤ 82 * 2 ^ n

end Statements
end MachineProofs.CayleyDickson
