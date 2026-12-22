module

public import specs.«2609.11588».StandardRealRoot
public import specs.«2609.11588».PackedRoot

/-!
# Standard real alternating-product family in the tower basis

Source: `sources/literature/FastCD2026/paper.pdf`, Corollary 2.1,
Proposition 4.2's real-root paragraph, and the small-dimensional
counts in its proof. Original real operands are supplied in the
`2^n-1` nonunit coordinates. Direct levels zero, one and two do
not execute a complex child. Every higher root executes exactly
one complete complex kernel of the preceding level.

The exact source address layout is used on entry and exit.
Recovery uses the actual real/imaginary output ports of that
child; the identities below connect the copies and final updates
to the source's one-call alternating-product formula.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic

/-- Whole imaginary operands in the original real tower basis. -/
def standardRealKernelOperand (n : ℕ) (input : Bool × NonunitIndex n → ℝ) (side : Bool) :
    Coordinates ℝ n := insertNonunit n (fun i => input (side, i))

/-- Exactly the two interleaved arrays supplied to the sole
actual child after selection of the source split coordinates. -/
def standardRealKernelChildInput (choices : StandardComplexKernelChoices) (n : ℕ)
    (input : Bool × NonunitIndex (n + 1) → ℝ) : Bool × (NonunitIndex n × Bool) → ℝ :=
  standardRealRootChildInput (packedRootReadInput choices.tower n input)

/-- Complete actual one-call node, including its initialized
source-address selection and final output copies. -/
noncomputable def standardRealKernelNode (choices : StandardComplexKernelChoices) (n : ℕ)
    (pivot : NonunitIndex n) (child : StandardComplexKernelProgram n) : PackedRootProgram ℝ (n + 1) :=
  packedRootRelabel choices.tower n (standardRealRootProgram pivot child)

/-- Actual standard real alternating kernel. Higher roots call
the complete counted complex family, including its octonion leaf. -/
noncomputable def standardRealKernelProgram (choices : StandardComplexKernelChoices) :
    (n : ℕ) → PackedRootProgram ℝ n
  | 0 => packedRootZero 0
  | 1 => packedRootZero 1
  | 2 => packedRootRelabel choices.tower 1 (standardBProgram (choices.tower.pivot 0))
  | n + 3 => standardRealKernelNode choices (n + 2) (choices.tower.pivot (n + 1))
      (standardComplexKernelProgram choices (n + 2))

/-- Source full-coordinate real-root formula, with its one
actual complex child run retained explicitly. -/
noncomputable def standardRealKernelNodeValue (choices : StandardComplexKernelChoices) (n : ℕ)
    (child : StandardComplexKernelProgram n) (input : Bool × NonunitIndex (n + 1) → ℝ) :
    Coordinates ℝ (n + 1) :=
  let z := insertNonunit n (standardComplexArray (child.run (standardRealKernelChildInput choices n input)))
  nonrecursive (fun _ => (-1 : ℝ)) n (standardRealKernelOperand (n + 1) input false)
    (standardRealKernelOperand (n + 1) input true) +
    pair (projectCoefficients Complex.reLm n z) (-projectCoefficients Complex.imLm n z)

namespace Statements

/-- The source's two recovery maps for the standard real root
are exactly real and imaginary coordinate extraction. -/
abbrev StandardRealComplexRecovery : Prop :=
  (∀ r r' : ℝ, Complex.reLm (algebraMap ℝ ℂ r + Complex.I * algebraMap ℝ ℂ r') = r) ∧
  (∀ r r' : ℝ, Complex.imLm (algebraMap ℝ ℂ r + Complex.I * algebraMap ℝ ℂ r') = r')

/-- Inserting the literal real-root outputs gives its nonrecursive
result plus the real child vector in the first half and minus the
imaginary child vector in the second half. The scalar is copied. -/
abbrev StandardRealKernelUnpackValue : Prop := ∀ (n : ℕ) (child : StandardComplexKernelProgram n)
  (input : Bool × SharpBIndex (NonunitIndex n) → ℝ),
  unpackSharp n (standardRealRootValue child input) =
    unpackSharp n (sharpBValue (-1 : ℝ) (fun _ => 1)
      (fun i => input (false, i)) (fun i => input (true, i))) +
    pair (insertNonunit n (fun i => child.run (standardRealRootChildInput input) (i, false)))
      (-insertNonunit n (fun i => child.run (standardRealRootChildInput input) (i, true)))

/-- Actual interleaved inputs decode to exactly the included
real vectors `u+is,v+it` in the source's lower-level basis. -/
abbrev StandardRealKernelChildDecode : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ)
  (input : Bool × NonunitIndex (n + 1) → ℝ) (side : Bool),
  standardComplexKernelOperand n (standardRealKernelChildInput choices n input) side =
    mapCoefficients (algebraMap ℝ ℂ) n (left (standardRealKernelOperand (n + 1) input side)) +
      Complex.I • mapCoefficients (algebraMap ℝ ℂ) n
        (imaginaryPart (right (standardRealKernelOperand (n + 1) input side)))

/-- Exact actual node semantics for arbitrary actual child code. -/
abbrev StandardRealKernelNodeCorrect : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ)
  (pivot : NonunitIndex n) (child : StandardComplexKernelProgram n) (input : Bool × NonunitIndex (n + 1) → ℝ),
  insertNonunit (n + 1) ((standardRealKernelNode choices n pivot child).run input) =
    standardRealKernelNodeValue choices n child input

/-- Exact real-root arithmetic and full storage, with one
occurrence of the actual complex child's counters and workspace. -/
abbrev StandardRealKernelNodeCounts : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ)
  (pivot : NonunitIndex n) (child : StandardComplexKernelProgram n),
  (standardRealKernelNode choices n pivot child).variableProducts = child.variableProducts + 6 * (2 ^ n - 1) ∧
  (standardRealKernelNode choices n pivot child).additions = child.additions + (6 * (2 ^ n - 1) - 1) ∧
  (standardRealKernelNode choices n pivot child).fineFixedScalarProducts = child.fineFixedScalarProducts ∧
  (standardRealKernelNode choices n pivot child).fineCost = child.fineCost + (12 * (2 ^ n - 1) - 1) ∧
  (standardRealKernelNode choices n pivot child).auxiliaryStorage = child.auxiliaryStorage + 32 * (2 ^ n - 1) + 20

/-- One-call correctness of the real root for any actual child
that computes the standard complex alternating product. -/
abbrev StandardRealKernelNodeAlternating : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ)
  (pivot : NonunitIndex n) (child : StandardComplexKernelProgram n),
  (∀ input, insertNonunit n (standardComplexArray (child.run input)) =
    alternating (fun _ => (-1 : ℂ)) (1 / 2) n
      (standardComplexKernelOperand n input false) (standardComplexKernelOperand n input true)) →
  ∀ input, insertNonunit (n + 1) ((standardRealKernelNode choices n pivot child).run input) =
    alternating (fun _ => (-1 : ℝ)) (1 / 2) (n + 1)
      (standardRealKernelOperand (n + 1) input false) (standardRealKernelOperand (n + 1) input true)

/-- The complete actual real alternating family is correct at
every level, with the actual complex child charged in higher roots. -/
abbrev StandardRealKernelProgramAlternating : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ)
  (input : Bool × NonunitIndex n → ℝ),
  insertNonunit n ((standardRealKernelProgram choices n).run input) =
    alternating (fun _ => (-1 : ℝ)) (1 / 2) n
      (standardRealKernelOperand n input false) (standardRealKernelOperand n input true)

/-- The exact small real alternating-kernel counts, before
full scalar-imaginary product reconstruction is added. -/
abbrev StandardRealKernelSmallCounts : Prop := ∀ choices : StandardComplexKernelChoices,
  (standardRealKernelProgram choices 2).variableProducts = 6 ∧
  (standardRealKernelProgram choices 2).additions = 3 ∧
  (standardRealKernelProgram choices 2).fineFixedScalarProducts = 0 ∧
  (standardRealKernelProgram choices 2).fineCost = 9 ∧
  (standardRealKernelProgram choices 2).auxiliaryStorage = 24 ∧
  (standardRealKernelProgram choices 3).variableProducts = 36 ∧
  (standardRealKernelProgram choices 3).additions = 41 ∧
  (standardRealKernelProgram choices 3).fineFixedScalarProducts = 0 ∧
  (standardRealKernelProgram choices 3).fineCost = 77 ∧
  (standardRealKernelProgram choices 3).auxiliaryStorage = 211

/-- Proposition 4.2's real-root count identities for the actual
family at every level at least three. -/
abbrev StandardRealKernelRecursiveCounts : Prop := ∀ (choices : StandardComplexKernelChoices) (k : ℕ), 2 ≤ k →
  (standardRealKernelProgram choices (k + 1)).variableProducts =
    (standardComplexKernelProgram choices k).variableProducts + 6 * (2 ^ k - 1) ∧
  (standardRealKernelProgram choices (k + 1)).additions =
    (standardComplexKernelProgram choices k).additions + (6 * (2 ^ k - 1) - 1) ∧
  (standardRealKernelProgram choices (k + 1)).fineFixedScalarProducts =
    (standardComplexKernelProgram choices k).fineFixedScalarProducts ∧
  (standardRealKernelProgram choices (k + 1)).fineCost =
    (standardComplexKernelProgram choices k).fineCost + (12 * (2 ^ k - 1) - 1) ∧
  (standardRealKernelProgram choices (k + 1)).auxiliaryStorage =
    (standardComplexKernelProgram choices k).auxiliaryStorage + 32 * (2 ^ k - 1) + 20

/-- Full auxiliary coefficient storage, including the real root,
its complete complex child, and every actual copy frame, is linear. -/
abbrev StandardRealKernelStorage : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ),
  (standardRealKernelProgram choices n).auxiliaryStorage ≤ 70 * 2 ^ n

end Statements
end MachineProofs.CayleyDickson
