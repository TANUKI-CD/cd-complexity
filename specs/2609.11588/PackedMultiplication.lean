module

public import specs.«2609.11588».PackedRoot
public import specs.«2609.11588».SharpMultiplication
public import specs.«2609.11588».PackedReconstruction
public import specs.Arithmetic.Bilinear

/-!
# Sharp multiplication with an actually evaluated alternating root

Source: `sources/2609.11588/main.tex`, Algorithm `alg:multiplication`,
Proposition `prop:correctness`, Theorem `thm:arithmetic`, Corollary
`thm:rank`, and Proposition `prop:workspace`.

At levels at least two this family includes the complete optimized
two-call root, followed by scalar-imaginary reconstruction. Level
one uses only scalar/mixed reconstruction and omits the addition
of a zero alternating vector. Level zero uses one scalar product.
The counters below are the evaluation counters with a prepared
fixed pool. The separately charged pairing-weight preparation is
not part of this definition; the product/rank formulas are unaffected
by that preparation, which contains no variable products.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Inverse full-coordinate address selection for scalar/vector
arrays. This is the read selector in `unpackScalarVector`. -/
def scalarVectorReadIndex (n : ℕ) (i : Fin n → Bool) : SharpResidualIndex (NonunitIndex n) :=
  if hi : i = (fun _ => false) then .inl () else .inr ⟨i, hi⟩

/-- Actual level-zero multiplication; the coordinate set has one
entry and there are no constants or auxiliary coefficients. -/
noncomputable def packedMultiplicationZero : Program R (Bool × (Fin 0 → Bool)) (Fin 0 → Bool) :=
  tabulateProgram 0 Fin.elim0 (fun i => .multiply (false, i) (true, i))

/-- Actual level-one evaluation, with no zero alternating term
added. The nonunit pairing has exactly one term. -/
noncomputable def packedMultiplicationOne (μ : ℕ → R) (choices : PackedKernelChoices) :
    Program R (Bool × (Fin 1 → Bool)) (Fin 1 → Bool) :=
  selectProgram (sharpResidualProgram (choices.pivot 0) (fun i => pairingWeights μ 1 i.val))
    (scalarVectorFullIndex 1) (scalarVectorReadIndex 1)

/-- Complete sharp `Mul_n` with the actual sharp two-call root
expanded at every level, including the direct small base cases. -/
noncomputable def packedMultiplicationProgram (model : CoefficientModel R S) (data : PackedRootData model) :
    (n : ℕ) → Program R (Bool × (Fin n → Bool)) (Fin n → Bool)
  | 0 => packedMultiplicationZero
  | 1 => packedMultiplicationOne data.kernel.parameter data.kernel.choices
  | n + 2 => selectProgram
      (sharpMultiplicationProgram (data.kernel.choices.pivot (n + 1))
        (fun i => pairingWeights data.kernel.parameter (n + 2) i.val) (packedRootProgram model data (n + 2)))
      (scalarVectorFullIndex (n + 2)) (scalarVectorReadIndex (n + 2))

namespace Statements

/-- Actual level-zero execution and all its exact counters. -/
abbrev PackedMultiplicationZeroCorrect : Prop :=
  (packedMultiplicationZero (R := R)).Computes (fun input => multiply (fun _ => 0) 0
    (fun i => input (false, i)) (fun i => input (true, i))) ∧
  (packedMultiplicationZero (R := R)).variableProducts = 1 ∧
  (packedMultiplicationZero (R := R)).additions = 0 ∧
  (packedMultiplicationZero (R := R)).fixedScalarProducts = 0 ∧
  (packedMultiplicationZero (R := R)).auxiliaryStorage = 0 ∧
  (packedMultiplicationZero (R := R)).SeparatedProducts

/-- The source's level-one omission of the zero alternating
vector gives the full product, with exact evaluation counts
`(4,2,1)` before the separately charged weight preparation. -/
abbrev PackedMultiplicationOneCorrect : Prop := ∀ (μ : ℕ → R) (half : R) (choices : PackedKernelChoices),
  half * 2 = 1 →
  (packedMultiplicationOne μ choices).Computes (fun input => multiply μ 1
    (fun i => input (false, i)) (fun i => input (true, i))) ∧
  (packedMultiplicationOne μ choices).variableProducts = 4 ∧
  (packedMultiplicationOne μ choices).additions = 2 ∧
  (packedMultiplicationOne μ choices).fixedScalarProducts = 1 ∧
  (packedMultiplicationOne μ choices).auxiliaryStorage = 15 ∧
  (packedMultiplicationOne μ choices).SeparatedProducts

/-- Proposition `prop:correctness`: the full actual sharp program
computes multiplication on all original full-coordinate operands. -/
abbrev PackedMultiplicationProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model),
  data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ n : ℕ, (packedMultiplicationProgram model data n).Computes (fun input => multiply data.kernel.parameter n
    (fun i => input (false, i)) (fun i => input (true, i)))

/-- The actual input-dependent products in the complete family
are fixed linear forms of the two separate original operands. -/
abbrev PackedMultiplicationProgramSeparated : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model) (n : ℕ),
  (packedMultiplicationProgram model data n).SeparatedProducts

/-- Exact reconstruction overhead on the actual root, including
the saved root output and every wrapper/pool coefficient. -/
abbrev PackedMultiplicationProgramCounts : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ), 2 ≤ n →
  (packedMultiplicationProgram model data n).variableProducts = (packedRootProgram model data n).variableProducts + (3 * 2 ^ n - 2) ∧
  (packedMultiplicationProgram model data n).additions = (packedRootProgram model data n).additions + (3 * 2 ^ n - 3) ∧
  (packedMultiplicationProgram model data n).fixedScalarProducts = (packedRootProgram model data n).fixedScalarProducts + (2 ^ n - 1) ∧
  (packedMultiplicationProgram model data n).auxiliaryStorage = (packedRootProgram model data n).auxiliaryStorage + 10 * (2 ^ n - 1) + 12

/-- Equation `eq:general-arithmetic-counts`, product column,
now as an exact count of the complete actual sharp evaluation.
The integer formula preserves the source's signed `n-3`. -/
abbrev PackedMultiplicationProgramVariableProducts : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ), 2 ≤ n → ((packedMultiplicationProgram model data n).variableProducts : ℤ) = generalProductBound data.kernel.beta n

/-- Actual evaluation bounds before the weight-preparation
cost `(0,N-1,N-1)` is added in the source's final accounting. -/
abbrev PackedMultiplicationEvaluationLinearBounds : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (n : ℕ), 2 ≤ n →
  (packedMultiplicationProgram model data n).additions ≤ (n - 1) * arithmeticKappaA model.dimension data.kernel.beta * 2 ^ (n - 1) + (3 * 2 ^ n - 3) ∧
  (packedMultiplicationProgram model data n).fixedScalarProducts ≤ (n - 1) * arithmeticKappaE model.dimension data.kernel.beta * 2 ^ (n - 1) + (2 ^ n - 1)

/-- Proposition `prop:workspace` for the full sharp evaluation,
including the root's complete reused lower kernel frame and pool. -/
abbrev PackedMultiplicationProgramStorage : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model) (n : ℕ),
  (packedMultiplicationProgram model data n).auxiliaryStorage ≤ (packedRootStorageConstant model data + 22) * 2 ^ n

/-- Corollary `thm:rank`, equation `eq:general-rank-bound`,
extracted from the verified separated products of this actual
sharp evaluation. `toNat` merely converts the nonnegative exact
integer product count to the rank's natural-number index. -/
abbrev PackedMultiplicationBilinearRank : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model),
  data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ n : ℕ, 2 ≤ n → HasBilinearRankAtMost (R := R) (multiply data.kernel.parameter n) (generalProductBound data.kernel.beta n).toNat

/-- The source's direct level-one rank bound is four, with its
zero alternating term omitted in actual instruction execution. -/
abbrev PackedMultiplicationBilinearRankOne : Prop := ∀ (μ : ℕ → R) (half : R), half * 2 = 1 →
  HasBilinearRankAtMost (R := R) (multiply μ 1) 4

/-- The `β_S=3` specialization in Corollary `cor:field-real`:
the actual two-call sharp evaluation gives `(9n-21)2^n+28`.
The source's field-extension constructions provide such formula
data separately; this statement applies whenever they are chosen. -/
abbrev PackedMultiplicationQuadraticRank : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model),
  data.kernel.beta = 3 → data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ n : ℕ, 2 ≤ n → HasBilinearRankAtMost (R := R) (multiply data.kernel.parameter n)
    (((9 * (n : ℤ) - 21) * (2 : ℤ) ^ n + 28).toNat)

end Statements
end MachineProofs.CayleyDickson
