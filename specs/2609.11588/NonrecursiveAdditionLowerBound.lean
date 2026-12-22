module

public import specs.Arithmetic.FusionAdditionMinimum
public import specs.Arithmetic.FusionOutputEvaluation
public import specs.«2609.11588».NonrecursiveOutputMatrix
public import specs.«2609.11588».StandardBFusion

/-!
# The unrestricted addition lower bound in Proposition 4.1

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 8–10. Put `m=|κ|` and `q=2m+1`. The two input
programs must produce all prescribed factor sums. The output
program receives the `18m` elementary product values as
independent inputs and computes the literal fusion matrix.
Every such input/output trace is allowed arbitrary reuse,
copying and free fixed real scaling. The total minimum is
`22m+2`, attained by the already verified actual evaluation.
No graph-realization assumption remains in these statements.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic

universe v
variable {κ : Type v} [Fintype κ] [DecidableEq κ]

namespace Statements

/-- The independent-product matrix is exactly the original
three-real-evaluation reconstruction, with the two real output
parts reordered only by the displayed pair of index positions. -/
abbrev SharpBFusedIndependentMatrix : Prop := ∀ (products : Fin 3 × SharpBTerm κ → ℝ) (output : SharpBIndex κ),
  let realValues := fun o : Fin 3 × SharpBIndex κ =>
    sharpBIndependentOutput (fun term => products (o.1, term)) o.2
  (fusionOutputMatrix (sharpBOutputRow (κ := κ)) sharpBOutputSign).mulVec products (false, output) =
    complexFusionReconstructionValue realValues (output, false) ∧
  (fusionOutputMatrix (sharpBOutputRow (κ := κ)) sharpBOutputSign).mulVec products (true, output) =
    complexFusionReconstructionValue realValues (output, true)

/-- The actual minimum over all independent-product output
traces is `18m`, by the fully proved transposition principle. -/
abbrev SharpBFusedOutputAdditionMinimum : Prop := ∀ _pivot : κ,
  linearMatrixAdditionMinimum (fusionOutputMatrix (sharpBOutputRow (κ := κ)) sharpBOutputSign) = 18 * Fintype.card κ

/-- Proposition 4.1's lower bound for arbitrary actual
linear traces with the prescribed factor classes and independent
output products: the combined input/output additions are at
least `22m+2`, even when all fixed scalings are free. -/
abbrev SharpBFusedAdditionLowerBound : Prop := ∀ _pivot : κ,
  ∀ (leftValues rightValues : List ((Bool × SharpBIndex κ → ℝ) →ₗ[ℝ] ℝ))
    (leftCount rightCount outputCount : ℕ),
    LinearFormProgram coordinateInputForms leftValues leftCount →
    LinearFormProgram coordinateInputForms rightValues rightCount →
    (∀ term : SharpBTerm κ, ∃ value ∈ leftValues,
      formMultiple (coordinatePairForm (false, sharpBLeft term)) value) →
    (∀ term : SharpBTerm κ, ∃ value ∈ rightValues,
      formMultiple (coordinatePairForm (false, sharpBRight term)) value) →
    LinearMatrixProgram (fusionOutputMatrix (sharpBOutputRow (κ := κ)) sharpBOutputSign) outputCount →
    22 * Fintype.card κ + 2 ≤ leftCount + rightCount + outputCount

/-- The full lower bound and the attaining actual program's
`18m` variable products and `22m+2` additions. Its execution
correctness and product separation are already specified in
`StandardBFusion.lean`; all resource counts concern that same
literal program rather than a value-level recurrence. -/
abbrev SharpBPrescribedAdditionOptimal : Prop :=
  SharpBFusedAdditionLowerBound (κ := κ) ∧ ∀ pivot : κ,
    (standardComplexBProgram pivot).variableProducts = 18 * Fintype.card κ ∧
    (standardComplexBProgram pivot).additions = 22 * Fintype.card κ + 2

/-- Proposition 4.1 at its literal tower dimensions:
`k≥2`, `m=2^(k-1)-1`. Positivity supplies an actual pivot,
and the unrestricted lower-bound statement above applies to
every prescribed input and independent-output trace at this size. -/
abbrev FastCDProposition41 : Prop := ∀ k : ℕ, 2 ≤ k →
  ∃ pivot : Fin (2 ^ (k - 1) - 1),
    (standardComplexBProgram pivot).variableProducts = 18 * (2 ^ (k - 1) - 1) ∧
    (standardComplexBProgram pivot).additions = 22 * (2 ^ (k - 1) - 1) + 2 ∧
    SharpBFusedAdditionLowerBound (κ := Fin (2 ^ (k - 1) - 1))

end Statements
end MachineProofs.CayleyDickson
