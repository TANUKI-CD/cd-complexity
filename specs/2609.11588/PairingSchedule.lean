module

public import specs.«2609.11588».Basic
public import specs.Arithmetic.Reduction
public import Mathlib.Data.Fintype.Pi

/-!
# Diagonal weighted pairings and their concrete arithmetic program

Source: `sources/2609.11588/main.tex`, Section 2's diagonal pairing
and quadratic form in equation `eq:weights`,
the pairing terms in equation `eq:nonrecursive-map`, and the
reconstruction and weight preparation in Theorem `thm:arithmetic`.

This file identifies the recursive algebraic pairing with its
coordinate weight table and supplies the evaluation program once that
fixed table has been prepared. The cost of preparing the table is a
separate step; it is not included in this evaluation program's count.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u
variable {R : Type u} [CommRing R]

/-- The diagonal coefficient weights: left-half weights are inherited,
and right-half weights acquire the factor `-μₙ`. The unit weight is one. -/
def pairingWeights (μ : ℕ → R) : (n : ℕ) → Coordinates R n
  | 0 => fun _ => 1
  | n + 1 => pair (pairingWeights μ n) ((-μ (n + 1)) • pairingWeights μ n)

/-- Evaluation of a prepared weighted pairing by the verified scalar
contraction program. Every variable product reads one coordinate of
each operand, and the shared weight table is counted in storage. -/
noncomputable def pairingProgram (μ : ℕ → R) (n : ℕ) :
    Arithmetic.Program R (Bool × (Fin n → Bool)) Unit :=
  Arithmetic.weightedDotProgram (pairingWeights μ n)

namespace Statements

/-- The doubled diagonal weight table matches the recursive pairing's
two halves, including the sign on the second half. -/
abbrev PairingWeightHalves (μ : ℕ → R) : Prop := ∀ n : ℕ,
  left (pairingWeights μ (n + 1)) = pairingWeights μ n ∧
  right (pairingWeights μ (n + 1)) = (-μ (n + 1)) • pairingWeights μ n

/-- Equation `eq:weights`, pairing formula: the coordinate sum used to evaluate
all scalar contractions in the algorithm. -/
abbrev PairingWeightFormula (μ : ℕ → R) : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  pairing μ n x y = ∑ i : Fin n → Bool, pairingWeights μ n i * (x i * y i)

/-- Equation `eq:weights`, quadratic formula: specialize the pairing
to two equal arguments to recover the source's weighted sum of squares. -/
abbrev QuadraticWeightFormula (μ : ℕ → R) : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  quadratic μ n x = ∑ i : Fin n → Bool, pairingWeights μ n i * x i ^ 2

/-- Correctness and exact counts for evaluation using an already
prepared weight table. Preparation of the weights is additional work. -/
abbrev PairingProgramCorrect (μ : ℕ → R) : Prop := ∀ n : ℕ,
  (pairingProgram μ n).Computes (fun input _ => pairing μ n
    (fun i => input (false, i)) (fun i => input (true, i))) ∧
  (pairingProgram μ n).SeparatedProducts ∧
  (pairingProgram μ n).cost = 3 * 2 ^ n ∧
  (pairingProgram μ n).variableProducts = 2 ^ n ∧
  (pairingProgram μ n).auxiliaryStorage = 3 * 2 ^ n + 2

end Statements
end MachineProofs.CayleyDickson
