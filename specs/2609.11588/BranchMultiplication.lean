module

public import specs.«2609.11588».BranchRoot
public import specs.«2609.11588».SharpArithmetic

/-!
# Complete multiplication with the branching routine `AltR_n`

Source: `sources/2609.11588/main.tex`, Algorithm `alg:multiplication`
(`Mul_n` calling `AltR_n`), Proposition `prop:correctness`, Theorem
`thm:arithmetic` (the bounds `eq:general-arithmetic-counts` for
`n ≥ 1`), Proposition `prop:workspace`, and Corollary `thm:rank`
(the bound `eq:general-rank-bound`).

`Mul_n` reconstructs the product from the scalar and imaginary parts
and the output of `AltR_n` by `eq:scalar--imaginary`. Levels `0` and
`1` are the direct base cases. The counted computation also includes
the executed preparation of the pairing weights and its installation
in the fixed pool, as in `SharpArithmetic.lean`. The constructed data
depend only on the source hypotheses; the branch choice is any
admissible one, in particular the selection rule of the algorithm.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The actual program for `Mul_n` with the branching `AltR_n`:
the product in `R` at level `0`, the direct level-one evaluation,
and otherwise the scalar-imaginary reconstruction around `AltR_n`. -/
noncomputable def branchMultiplicationProgram (model : CoefficientModel R S) (data : PackedRootData model)
    (policy : ℕ → RootBranch R S) : (n : ℕ) → Program R (Bool × (Fin n → Bool)) (Fin n → Bool)
  | 0 => packedMultiplicationZero
  | 1 => packedMultiplicationOne data.kernel.parameter data.kernel.choices
  | n + 2 => selectProgram
      (sharpMultiplicationProgram (data.kernel.choices.pivot (n + 1))
        (fun i => pairingWeights data.kernel.parameter (n + 2) i.val) (branchRootProgram model data policy (n + 2)))
      (scalarVectorFullIndex (n + 2)) (scalarVectorReadIndex (n + 2))

/-- The variable-input evaluator whose fixed pool is installed from
the executed preparation of the pairing weights. -/
noncomputable def branchPreparedMultiplication (model : CoefficientModel R S) (data : PackedRootData model)
    (policy : ℕ → RootBranch R S) (n : ℕ) :=
  weightPreparedProgram data.kernel.parameter n (branchMultiplicationProgram model data policy n)

namespace Statements

/-- Proposition `prop:correctness`: the complete program computes
`Mul_n(x,y)=xy` at every level `n ≥ 0`. -/
abbrev BranchMultiplicationProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S), data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv → AdmissibleRootPolicy data.kernel.root policy →
  ∀ n : ℕ, (branchMultiplicationProgram model data policy n).Computes (fun input =>
    multiply data.kernel.parameter n (fun i => input (false, i)) (fun i => input (true, i)))

/-- The bilinearity of Theorem `thm:intro-main` for this program:
every product multiplies separate fixed linear forms of `x` and `y`. -/
abbrev BranchMultiplicationProgramSeparated : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S) (n : ℕ), (branchMultiplicationProgram model data policy n).SeparatedProducts

/-- The reconstruction `eq:scalar--imaginary` adds `3N-2` products,
`3N-3` additions, `N-1` weight multiplications and a linear frame to
the evaluation of `AltR_n`, `N=2^n`. -/
abbrev BranchMultiplicationProgramCounts : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S) (n : ℕ), 2 ≤ n →
  (branchMultiplicationProgram model data policy n).variableProducts =
    (branchRootProgram model data policy n).variableProducts + (3 * 2 ^ n - 2) ∧
  (branchMultiplicationProgram model data policy n).additions =
    (branchRootProgram model data policy n).additions + (3 * 2 ^ n - 3) ∧
  (branchMultiplicationProgram model data policy n).fixedScalarProducts =
    (branchRootProgram model data policy n).fixedScalarProducts + (2 ^ n - 1) ∧
  (branchMultiplicationProgram model data policy n).auxiliaryStorage =
    (branchRootProgram model data policy n).auxiliaryStorage + 10 * (2 ^ n - 1) + 12

/-- Theorem `thm:arithmetic`, equation `eq:general-arithmetic-counts`,
for `n ≥ 1` and every branch choice, including the executed weight
preparation: `M ≤ (3β_S(n-3)+6)2^n+12β_S-8`,
`A ≤ (κ_A(n-1)+8)2^(n-1)-4`, `E ≤ (κ_E(n-1)+4)2^(n-1)-2`. The
corrections `-4,-2` are written as `+4,+2` on the left. -/
abbrev BranchArithmeticCounts : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S) (n : ℕ), 1 ≤ n →
  (weightPreparedVariableProducts data.kernel.parameter n (branchMultiplicationProgram model data policy n) : ℤ) ≤
    generalProductBound data.kernel.beta n ∧
  weightPreparedAdditions data.kernel.parameter n (branchMultiplicationProgram model data policy n) + 4 ≤
    (arithmeticKappaA model.dimension data.kernel.beta * (n - 1) + 8) * 2 ^ (n - 1) ∧
  weightPreparedFixedProducts data.kernel.parameter n (branchMultiplicationProgram model data policy n) + 2 ≤
    (arithmeticKappaE model.dimension data.kernel.beta * (n - 1) + 4) * 2 ^ (n - 1)

/-- Proposition `prop:correctness` and the separated products for
the evaluator after the executed preparation and installation. -/
abbrev BranchPreparedMultiplicationCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S), data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv → AdmissibleRootPolicy data.kernel.root policy →
  ∀ n : ℕ,
  (branchPreparedMultiplication model data policy n).Computes (fun input =>
    multiply data.kernel.parameter n (fun i => input (false, i)) (fun i => input (true, i))) ∧
  (branchPreparedMultiplication model data policy n).SeparatedProducts

/-- Proposition `prop:workspace`: the complete sequential computation,
with all preparation, installation and evaluation storage retained,
uses at most `(3C+74)2^n` auxiliary coefficients of `R`, where `C`
depends on the fixed data and not on `n` or the branch choice. -/
abbrev BranchPreparedMultiplicationStorage : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S) (n : ℕ),
  weightPreparedStorage data.kernel.parameter n (branchMultiplicationProgram model data policy n) ≤
    (3 * branchRootStorageConstant model data + 74) * 2 ^ n

/-- Corollary `thm:rank`, equation `eq:general-rank-bound`, for
`n ≥ 1`, from the separated products of this evaluation. -/
abbrev BranchMultiplicationBilinearRank : Prop := ∀ (model : CoefficientModel R S) (data : PackedRootData model)
  (policy : ℕ → RootBranch R S), data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv → AdmissibleRootPolicy data.kernel.root policy →
  ∀ n : ℕ, 1 ≤ n → HasBilinearRankAtMost (R := R) (multiply data.kernel.parameter n)
    (generalProductBound data.kernel.beta n).toNat

/-- Theorem `thm:arithmetic`, Proposition `prop:workspace` and
Proposition `prop:correctness` for Algorithm `alg:multiplication`
with the branching `AltR_n`, from exactly the source hypotheses: a
finite coefficient model with unit generator, a chosen `β_S`-product
formula, `2 ∈ R^×`, unit parameters, `ρ_k²=μ_k` for `k ≥ 3` and
`π(1)=1`. The constructed program data do not depend on the branch
choice. Every admissible branch choice gives a correct evaluation;
every branch choice satisfies the bounds of
`eq:general-arithmetic-counts` for `n ≥ 1`; and one constant bounds
the storage for all levels and branch choices. -/
abbrev BranchArithmeticSourceEvaluation : Prop := ∀ (model : CoefficientModel R S) (unit : CoefficientUnit model)
  (β : ℕ) (_hβ : 0 < β) (formula : CoefficientFormula model β) (μ : ℕ → R) (ρ : ℕ → S) (π : S →ₗ[R] R),
  IsUnit (2 : R) → (∀ k : ℕ, 1 ≤ k → IsUnit (μ k)) →
  (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap R S (μ k)) → π 1 = 1 →
  ∃ data : PackedRootData model,
    data.unit = unit ∧ data.kernel.beta = β ∧ HEq data.kernel.formula formula ∧
    data.kernel.parameter = μ ∧ data.kernel.root = ρ ∧ data.projection = π ∧
    (∀ policy : ℕ → RootBranch R S, AdmissibleRootPolicy ρ policy → ∀ n : ℕ,
      (branchPreparedMultiplication model data policy n).Computes (fun input => multiply μ n
        (fun i => input (false, i)) (fun i => input (true, i))) ∧
      (branchPreparedMultiplication model data policy n).SeparatedProducts) ∧
    (∀ (policy : ℕ → RootBranch R S) (n : ℕ), 1 ≤ n →
      (weightPreparedVariableProducts μ n (branchMultiplicationProgram model data policy n) : ℤ) ≤
        generalProductBound β n ∧
      weightPreparedAdditions μ n (branchMultiplicationProgram model data policy n) + 4 ≤
        (arithmeticKappaA model.dimension β * (n - 1) + 8) * 2 ^ (n - 1) ∧
      weightPreparedFixedProducts μ n (branchMultiplicationProgram model data policy n) + 2 ≤
        (arithmeticKappaE model.dimension β * (n - 1) + 4) * 2 ^ (n - 1)) ∧
    ∃ C_space : ℕ, ∀ (policy : ℕ → RootBranch R S) (n : ℕ),
      weightPreparedStorage μ n (branchMultiplicationProgram model data policy n) ≤ C_space * 2 ^ n

end Statements
end MachineProofs.CayleyDickson
