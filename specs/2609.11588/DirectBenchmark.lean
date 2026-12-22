module

public import specs.LoopAlgebras.Decomposition
public import specs.Arithmetic.EfficientMatrices
public import specs.Arithmetic.ProductResources
public import specs.Arithmetic.FinePools

/-!
# The direct standard-basis multiplication benchmark

Source: `sources/literature/FastCD2026/paper.pdf`, pp. 15–16,
the direct multiplication recurrence and its closed counts.
The actual evaluator below expands each output into its `N`
signed coordinate products, using the already specified exact
standard-basis sign rule. Its `N²` separate products and `N`
nonempty sums implement the same direct basis expansion as
four recursive half-size products. Only stored signs are used,
so its fine fixed-scalar count is zero. The full quadratic
coefficient table and all program frames are included in storage.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u
variable {R : Type u} [CommRing R]

/-- A direct product contributing to output `k` is indexed by
`(k,i)` and multiplies `x_i` by `y_(i XOR k)`. -/
abbrev DirectBasisTerm (n : ℕ) := LoopAlgebras.Index n × LoopAlgebras.Index n

/-- The first original input coordinate of a direct product. -/
def directBasisLeft (n : ℕ) (t : DirectBasisTerm n) : LoopAlgebras.Index n := t.2

/-- The second original input coordinate, fixed by its XOR output. -/
def directBasisRight (n : ℕ) (t : DirectBasisTerm n) : LoopAlgebras.Index n :=
  LoopAlgebras.xorIndex t.2 t.1

/-- The actual `N`-term signed sum for every output. Its pivot
is the zero word, and every other term costs one addition. -/
noncomputable def directBasisReconstruction (n : ℕ) :
    Program R (DirectBasisTerm n) (LoopAlgebras.Index n) :=
  efficientMatrixProgram (fun _ => false) (fun k i => (k, i))
    (fun k i => LoopAlgebras.signCoefficient R (LoopAlgebras.twist n i (LoopAlgebras.xorIndex i k)))

/-- Complete direct standard multiplication with every selected
product computed once before its actual signed reconstruction. -/
noncomputable def directMultiplicationProgram (n : ℕ) :
    Program R (Bool × LoopAlgebras.Index n) (LoopAlgebras.Index n) :=
  productProgram (directBasisReconstruction n) (directBasisLeft n) (directBasisRight n)

namespace Statements

/-- The signed-XOR basis rule gives precisely the direct
`N`-term coordinate formula used in this evaluator. -/
abbrev DirectProductCoordinates : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  multiply (fun _ => (-1 : R)) n x y = fun k =>
    ∑ i : LoopAlgebras.Index n,
      LoopAlgebras.signCoefficient R (LoopAlgebras.twist n i (LoopAlgebras.xorIndex i k)) *
        (x i * y (LoopAlgebras.xorIndex i k))

/-- The actual direct reconstruction performs `N(N-1)`
additions and only free fixed sign products; its matrix and
all reusable registers are counted in auxiliary storage. -/
abbrev DirectBasisReconstructionCounts : Prop := ∀ n : ℕ,
  (directBasisReconstruction (R := R) n).variableProducts = 0 ∧
  (directBasisReconstruction (R := R) n).additions = (2 ^ n) ^ 2 - 2 ^ n ∧
  (directBasisReconstruction (R := R) n).fineFixedScalarProducts = 0 ∧
  (directBasisReconstruction (R := R) n).fineCost = (2 ^ n) ^ 2 - 2 ^ n ∧
  (directBasisReconstruction (R := R) n).auxiliaryStorage = (2 ^ n) ^ 2 + 2 * 2 ^ n + 1

/-- Executing the complete actual direct program returns the
original standard Cayley–Dickson product at every level. -/
abbrev DirectMultiplicationProgramCorrect : Prop := ∀ n : ℕ,
  (directMultiplicationProgram (R := R) n).Computes (fun input =>
    multiply (fun _ => (-1 : R)) n (fun i => input (false, i)) (fun i => input (true, i)))

/-- The source's direct benchmark counts `M=N²`, `A=N²-N`,
`E=0`, and `T=2N²-N` hold for this actual complete evaluator. -/
abbrev DirectMultiplicationProgramCounts : Prop := ∀ n : ℕ,
  (directMultiplicationProgram (R := R) n).variableProducts = (2 ^ n) ^ 2 ∧
  (directMultiplicationProgram (R := R) n).additions = (2 ^ n) ^ 2 - 2 ^ n ∧
  (directMultiplicationProgram (R := R) n).fineFixedScalarProducts = 0 ∧
  (directMultiplicationProgram (R := R) n).fineCost = 2 * (2 ^ n) ^ 2 - 2 ^ n ∧
  (directMultiplicationProgram (R := R) n).auxiliaryStorage = 2 * (2 ^ n) ^ 2 + 3 * 2 ^ n + 2

/-- Each actual direct product still pairs a first-operand
coordinate with a second-operand coordinate. -/
abbrev DirectMultiplicationProgramSeparated : Prop := ∀ n : ℕ,
  (directMultiplicationProgram (R := R) n).SeparatedProducts

/-- The actual direct counter families satisfy the displayed
four-child recurrences and the scalar initial conditions. -/
abbrev DirectBenchmarkRecurrences : Prop :=
  (directMultiplicationProgram (R := R) 0).variableProducts = 1 ∧
  (directMultiplicationProgram (R := R) 0).additions = 0 ∧
  ∀ n : ℕ,
    (directMultiplicationProgram (R := R) (n + 1)).variableProducts =
      4 * (directMultiplicationProgram (R := R) n).variableProducts ∧
    (directMultiplicationProgram (R := R) (n + 1)).additions =
      4 * (directMultiplicationProgram (R := R) n).additions + 2 ^ (n + 1)

end Statements
end MachineProofs.CayleyDickson
