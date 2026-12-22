module

public import specs.«2609.11588».PackedOneRoot
public import specs.«2609.11588».PackedMultiplication

/-!
# Full multiplication with the source's one-call root

Source: `sources/2609.11588/main.tex`, Corollary `cor:one-call`,
equation `eq:one-call-counts` in Theorem `thm:arithmetic`, equation
`eq:one-call-rank-bound` in Corollary `thm:rank`, and equation
`eq:field-one-call-bound` in Corollary `cor:field-real`.

This family runs the actual one-call root before reconstruction
reads its saved output. Levels zero and one use the already proved
direct scalar and scalar-imaginary programs; level two uses the
direct `B_2` root and does not require recovery identities. At a
higher level, only that top level's identities are required.
The counters are evaluation counts with a prepared fixed pool;
the separately charged weight-preparation linkage is additional.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Complete actual full-coordinate multiplication family with
one root child and the original direct small base cases. -/
noncomputable def packedOneMultiplicationProgram (model : CoefficientModel R S) (data : PackedOneRootData model) :
    (n : ℕ) → Program R (Bool × (Fin n → Bool)) (Fin n → Bool)
  | 0 => packedMultiplicationZero
  | 1 => packedMultiplicationOne data.kernel.parameter data.kernel.choices
  | n + 2 => selectProgram
      (sharpMultiplicationProgram (data.kernel.choices.pivot (n + 1))
        (fun i => pairingWeights data.kernel.parameter (n + 2) i.val) (packedOneRootProgram model data (n + 2)))
      (scalarVectorFullIndex (n + 2)) (scalarVectorReadIndex (n + 2))

namespace Statements

/-- Algorithm `alg:multiplication` with its one-call root gives
the actual product on all original full-coordinate inputs. The
recovery identities are required only at the current top level. -/
abbrev PackedOneMultiplicationProgramCorrect : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model),
  data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ n : ℕ, (3 ≤ n → OneRootRecoveryAt model data n) →
  (packedOneMultiplicationProgram model data n).Computes (fun input => multiply data.kernel.parameter n
    (fun i => input (false, i)) (fun i => input (true, i)))

/-- Every actual variable multiplication in the complete one-call
family is separated in the two original multiplication operands. -/
abbrev PackedOneMultiplicationProgramSeparated : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model) (n : ℕ),
  (packedOneMultiplicationProgram model data n).SeparatedProducts

/-- Exact scalar-imaginary reconstruction overhead and complete
saved-root storage, on top of the actually computed one-call root. -/
abbrev PackedOneMultiplicationProgramCounts : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model)
  (n : ℕ), 2 ≤ n →
  (packedOneMultiplicationProgram model data n).variableProducts = (packedOneRootProgram model data n).variableProducts + (3 * 2 ^ n - 2) ∧
  (packedOneMultiplicationProgram model data n).additions = (packedOneRootProgram model data n).additions + (3 * 2 ^ n - 3) ∧
  (packedOneMultiplicationProgram model data n).fixedScalarProducts = (packedOneRootProgram model data n).fixedScalarProducts + (2 ^ n - 1) ∧
  (packedOneMultiplicationProgram model data n).auxiliaryStorage = (packedOneRootProgram model data n).auxiliaryStorage + 10 * (2 ^ n - 1) + 12

/-- Equation `eq:one-call-counts` as the exact actual program
product count. The signed integer `n-3` includes the direct `n=2`
case correctly; the absent lower subtree contributes zero there. -/
abbrev PackedOneMultiplicationProgramVariableProducts : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model)
  (n : ℕ), 2 ≤ n → ((packedOneMultiplicationProgram model data n).variableProducts : ℤ) = oneCallProductBound data.kernel.beta n

/-- As in the arithmetic theorem, one-call evaluation fits the
two-call global addition and fixed-product bounds, before adding
the source's separately charged weight preparation. -/
abbrev PackedOneMultiplicationEvaluationLinearBounds : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model)
  (n : ℕ), 2 ≤ n →
  (packedOneMultiplicationProgram model data n).additions ≤ (n - 1) * arithmeticKappaA model.dimension data.kernel.beta * 2 ^ (n - 1) + (3 * 2 ^ n - 3) ∧
  (packedOneMultiplicationProgram model data n).fixedScalarProducts ≤ (n - 1) * arithmeticKappaE model.dimension data.kernel.beta * 2 ^ (n - 1) + (2 ^ n - 1)

/-- Proposition `prop:workspace` for the actual full one-call
evaluation, including the complete child frame and fixed pools. -/
abbrev PackedOneMultiplicationProgramStorage : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model) (n : ℕ),
  (packedOneMultiplicationProgram model data n).auxiliaryStorage ≤ (packedOneRootStorageConstant model data + 22) * 2 ^ n

/-- Equation `eq:one-call-rank-bound`, extracted from the actual
complete separated evaluation and its exact product count. -/
abbrev PackedOneMultiplicationBilinearRank : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model),
  data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ n : ℕ, 2 ≤ n → (3 ≤ n → OneRootRecoveryAt model data n) →
  HasBilinearRankAtMost (R := R) (multiply data.kernel.parameter n) (oneCallProductBound data.kernel.beta n).toNat

/-- The same printed one-call formula is four at `n=1`,
independently of the chosen coefficient formula's product count. -/
abbrev OneCallProductBoundOne : Prop := ∀ β : ℕ, oneCallProductBound β 1 = 4

/-- The complete `eq:one-call-rank-bound`, including `n=1`
and `n=2` without a recovery requirement. -/
abbrev PackedOneMultiplicationBilinearRankAll : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model),
  data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ n : ℕ, 1 ≤ n → (3 ≤ n → OneRootRecoveryAt model data n) →
  HasBilinearRankAtMost (R := R) (multiply data.kernel.parameter n) (oneCallProductBound data.kernel.beta n).toNat

/-- The `β_S=3` specialization of the one-call integer formula
is exactly the polynomial printed in `eq:field-one-call-bound`. -/
abbrev QuadraticOneCallProductBudget : Prop := ∀ n : ℕ,
  oneCallProductBound 3 n = (9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10

/-- Equation `eq:field-one-call-bound` for any chosen quadratic
three-product coefficient data, including the direct `n=1,2`
cases without a recovery requirement. Only a higher top level
needs its two source recovery maps. -/
abbrev PackedOneMultiplicationQuadraticRank : Prop := ∀ (model : CoefficientModel R S) (data : PackedOneRootData model),
  data.kernel.beta = 3 → data.kernel.half * 2 = 1 →
  KernelParameters (fun k => algebraMap R S (data.kernel.parameter k)) (algebraMap R S data.kernel.half)
    data.kernel.root data.kernel.rootInv →
  ∀ n : ℕ, 1 ≤ n → (3 ≤ n → OneRootRecoveryAt model data n) →
  HasBilinearRankAtMost (R := R) (multiply data.kernel.parameter n)
    (((9 * (n : ℤ) - 15) * (2 : ℤ) ^ (n - 1) + 10).toNat)

end Statements
end MachineProofs.CayleyDickson
