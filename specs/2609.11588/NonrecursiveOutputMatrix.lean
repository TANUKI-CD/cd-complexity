module

public import specs.«2609.11588».SharpNonrecursive
public import specs.Arithmetic.FusionOutputMatrix

/-!
# The prescribed six-product nonrecursive output matrix

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 8–10. The prescribed elementary products are the six
families already indexed by `SharpBTerm κ`. In the standard
tower, output `F_i` has coefficients `-1,+1` on families 0,1;
`G_i` has coefficients `+1,-1` on families 2,3; and the scalar
pairing difference has coefficients `+1,-1` on families 4,5.
No elementary product contributes to any other real output.
These explicit rows and signs instantiate the fusion output
blocks independently of algebraic relations among products.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe v
variable {κ : Type v}

/-- The unique real output receiving each elementary product:
families 0,1 go to `F`, 2,3 to `G`, and 4,5 to the scalar. -/
def sharpBOutputRow (t : SharpBTerm κ) : SharpBIndex κ :=
  if t.1.val < 2 then .inl t.2 else
    if t.1.val < 4 then .inr (.inr t.2) else .inr (.inl ())

/-- The six fixed standard signs in the original product order. -/
def sharpBOutputSign (t : SharpBTerm κ) : ℝ :=
  if t.1 = 0 ∨ t.1 = 3 ∨ t.1 = 5 then -1 else 1

/-- The real linear output stage on independent product values,
before their specialization to products of original inputs. -/
def sharpBIndependentOutput [Fintype κ] (products : SharpBTerm κ → ℝ) : SharpBIndex κ → ℝ :=
  Sum.elim (fun i => -products (0, i) + products (1, i))
    (Sum.elim (fun _ => (∑ i, products (4, i)) - ∑ i, products (5, i))
      (fun i => products (2, i) - products (3, i)))

namespace Statements

/-- Every literal output coefficient is a nonzero free sign. -/
abbrev SharpBOutputSigns : Prop := ∀ t : SharpBTerm κ,
  sharpBOutputSign t ≠ 0 ∧ fineScalarCost (sharpBOutputSign t) = 0

/-- The source's `m≥1` ensures every real output receives
at least one elementary product, including its scalar output. -/
abbrev SharpBOutputRowsSurjective : Prop := ∀ _pivot : κ,
  Function.Surjective (sharpBOutputRow (κ := κ))

/-- The signed row matrix equals the literal independent
output formulas; specializing its products gives exactly the
already specified standard nonrecursive map `B_k`. -/
abbrev SharpBOutputMatrixCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  (∀ (products : SharpBTerm κ → ℝ) (output : SharpBIndex κ),
    (∑ t : SharpBTerm κ, if sharpBOutputRow t = output then sharpBOutputSign t * products t else 0) =
      sharpBIndependentOutput products output) ∧
  (∀ x y : SharpBIndex κ → ℝ,
    sharpBIndependentOutput (fun t => x (sharpBLeft t) * y (sharpBRight t)) =
      sharpBValue (-1) (fun _ => 1) x y)

/-- The source output matrix has `2q` rows and `18m`
columns, with `q=2m+1` and `m=card κ`. -/
abbrev SharpBFusedOutputDimensions [Fintype κ] : Prop :=
  Fintype.card (Bool × SharpBIndex κ) = 2 * (2 * Fintype.card κ + 1) ∧
  Fintype.card (Fin 3 × SharpBTerm κ) = 18 * Fintype.card κ

/-- The actual prescribed standard output matrix satisfies
the no-zero-row and no-zero-column hypotheses of transposition. -/
abbrev SharpBFusedOutputNoZeroRowsColumns [DecidableEq κ] : Prop := ∀ _pivot : κ,
  (∀ output : Bool × SharpBIndex κ, ∃ column : Fin 3 × SharpBTerm κ,
    fusionOutputMatrix sharpBOutputRow sharpBOutputSign output column ≠ 0) ∧
  (∀ column : Fin 3 × SharpBTerm κ, ∃ output : Bool × SharpBIndex κ,
    fusionOutputMatrix sharpBOutputRow sharpBOutputSign output column ≠ 0)

/-- Producing the transposed standard matrix outputs needs
at least `2q` additions, by the independent pair-form bound. -/
abbrev SharpBFusedTransposeLowerBound [Fintype κ] [DecidableEq κ] : Prop := ∀ _pivot : κ,
  ∀ (values : List ((Bool × SharpBIndex κ → ℝ) →ₗ[ℝ] ℝ)) (count : ℕ),
    LinearFormProgram coordinateInputForms values count →
    (∀ column : Fin 3 × SharpBTerm κ, ∃ value ∈ values,
      formMultiple (fusionTransposeForm sharpBOutputRow sharpBOutputSign column) value) →
        2 * (2 * Fintype.card κ + 1) ≤ count

/-- Each original operand coordinate occurs among the
prescribed elementary factors, including its shared scalar. -/
abbrev SharpBFactorSelectorsSurjective : Prop := ∀ _pivot : κ,
  Function.Surjective (sharpBLeft (κ := κ)) ∧ Function.Surjective (sharpBRight (κ := κ))

/-- The two separate real input programs for the fused
`W` evaluation need at least `2q` additions in total, because
the prescribed factors require all coordinate sums on each side. -/
abbrev SharpBFusedInputLowerBound [Fintype κ] [DecidableEq κ] : Prop := ∀ _pivot : κ,
  ∀ (leftValues rightValues : List ((Bool × SharpBIndex κ → ℝ) →ₗ[ℝ] ℝ)) (leftCount rightCount : ℕ),
    LinearFormProgram coordinateInputForms leftValues leftCount →
    LinearFormProgram coordinateInputForms rightValues rightCount →
    (∀ t : SharpBTerm κ, ∃ value ∈ leftValues, formMultiple (coordinatePairForm (false, sharpBLeft t)) value) →
    (∀ t : SharpBTerm κ, ∃ value ∈ rightValues, formMultiple (coordinatePairForm (false, sharpBRight t)) value) →
      2 * (2 * Fintype.card κ + 1) ≤ leftCount + rightCount

end Statements
end MachineProofs.CayleyDickson
