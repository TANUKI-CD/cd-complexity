module

public import specs.CayleyDicksonOperations.Basic
public import specs.«2609.11588».TensorRank
public import specs.«2609.11588».ParameterizedAlternatingRank
public import specs.«2609.11588».QuadraticRanks
public import specs.LoopAlgebras.SharpCoefficients

/-!
# Tensor ranks of the Cayley–Dickson multiplication and commutator

Sources: `sources/2609.11588/main.tex` (arXiv 2609.11588 v5), Theorem 1.1
(`thm:intro-main`), Corollary 4.3 (`thm:rank`), Corollary 4.4
(`cor:field-real`) and its equations `eq:real-input-products` and
`eq:field-square-bound`, and Theorem A.2 (`thm:real-counts`), whose proof
counts the products of the real alternating-product root;
`sources/quasilinear-loop-algebras/main.tex` (v1), Remark 2.2
(`rem:products`), which uses the one-call root over every ring with two
invertible.

The commutator is `[x,y] = 2(x_v × y_v)` (Definition 2.2), and fixed
linear changes of the inputs and the output are free in the bilinear
model. Hence every decomposition of the alternating product on the
imaginary parts, and every decomposition of the full product, gives one
of the commutator with the same number of terms. The tensor rank is the
existing `bilinearTensorRank` of the structure-constant tensor, which is
the least number of terms of such a decomposition.

The lower bounds are flattenings. If `xy = Σ L_j(x)M_j(y)w_j`, then
setting `y = 1` writes every `x` in the span of the `w_j`, so the rank
of the multiplication is at least `N`. Every commutator lies in the
span of the `w_j` of a decomposition of the commutator, and for `n ≥ 2`
the commutators `[e_a,e_b] = ±2e_(a⊕b)` of distinct imaginary basis
vectors span the imaginary subspace, so the rank of the commutator is at
least `N - 1` over a field of characteristic other than two.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDicksonOperations

open Arithmetic CayleyDickson
universe u v

/-- The structure-constant tensor of the commutator of `A_n`. -/
noncomputable def commutatorTensor {R : Type u} [CommRing R] (n : ℕ) :
    BilinearTensor R (Coordinates R n) (Coordinates R n) (Coordinates R n) :=
  coordinateBilinearTensor (cdCommutator (R := R) n)

namespace Statements

variable {R : Type u} [CommRing R]

/-- Numerical tensor rank of the commutator tensor is the least length
of a decomposition into products of linear forms. -/
abbrev CommutatorTensorRankIff : Prop := ∀ n r : ℕ,
  bilinearTensorRank (commutatorTensor (R := R) n) ≤ r ↔
    HasBilinearRankAtMost (R := R) (cdCommutator (R := R) n) r

/-- `[x,y] = 2 Im(Im(x)Im(y))`: every decomposition of the product gives
one of the commutator with the same number of terms, over every
commutative ring. -/
abbrev CommutatorRankFromMultiplication : Prop := ∀ n r : ℕ,
  HasBilinearRankAtMost (R := R) (multiply (fun _ => (-1 : R)) n) r →
    HasBilinearRankAtMost (R := R) (cdCommutator (R := R) n) r

/-- `[x,y] = 2(x_v × y_v)`: every decomposition of the alternating product
on the nonunit coordinates gives one of the commutator. -/
abbrev CommutatorRankFromAlternating (half : R) : Prop := half * 2 = 1 → ∀ n r : ℕ,
  HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex n → R =>
    alternating (fun _ => (-1 : R)) half n (insertNonunit n x) (insertNonunit n y)) r →
  HasBilinearRankAtMost (R := R) (cdCommutator (R := R) n) r

/-- Over the reals, the products of the alternating-product root counted
in the proof of Theorem A.2 bound the commutator rank: `0`, `6` and `36`
at levels one to three and `(36n - 93)2^(n-3) + 12` for `n ≥ 4`. -/
abbrev RealCommutatorTensorRank : Prop :=
  bilinearTensorRank (commutatorTensor (R := ℝ) 1) ≤ 0 ∧
  bilinearTensorRank (commutatorTensor (R := ℝ) 2) ≤ 6 ∧
  bilinearTensorRank (commutatorTensor (R := ℝ) 3) ≤ 36 ∧
  ∀ n : ℕ, 4 ≤ n → bilinearTensorRank (commutatorTensor (R := ℝ) n) ≤
    (((36 * (n : ℤ) - 93) * 2 ^ (n - 3) + 12).toNat)

/-- Corollary 4.4, equation `eq:real-input-products` with `K = F(√-1)`,
and equation `eq:field-square-bound` when `-1` is a square: over every
field of characteristic other than two the commutator rank is at most
`(9n - 21)2^(n-1) + 12` for `n ≥ 2`. -/
abbrev FieldCommutatorTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → ∀ n : ℕ, 2 ≤ n →
    bilinearTensorRank (commutatorTensor (R := F) n) ≤ (((9 * (n : ℤ) - 21) * 2 ^ (n - 1) + 12).toNat)

/-- The case of Corollary 4.4 in which `-1` is a square, such as the
complex numbers or `F_q` with `q ≡ 1 (mod 4)`: the commutator rank is at
most `(3n - 6)2^n + 6` for `n ≥ 2`. -/
abbrev SquareRootFieldCommutatorTensorRank (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → IsSquare (-1 : F) → ∀ n : ℕ, 2 ≤ n →
    bilinearTensorRank (commutatorTensor (R := F) n) ≤ (((3 * (n : ℤ) - 6) * 2 ^ n + 6).toNat)

/-- Theorem 1.1 with the one-call root of Remark 2.2 (loop paper): over
every commutative ring in which two is invertible the commutator rank is
at most `(9n - 15)2^(n-1) + 10` for `n ≥ 1`. -/
abbrev RingCommutatorTensorRank : Prop := IsUnit (2 : R) → ∀ n : ℕ, 1 ≤ n →
  bilinearTensorRank (commutatorTensor (R := R) n) ≤ (((9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10).toNat)

/-- Theorem 1.1 and Corollary 4.3 with `S = R[ι]/(ι² + 1)`: over every
commutative ring in which two is invertible the tensor rank of the
multiplication of `A_n` is at most `(9n - 15)2^(n-1) + 10` for `n ≥ 1`. -/
abbrev RingMultiplicationTensorRank : Prop := IsUnit (2 : R) → ∀ n : ℕ, 1 ≤ n →
  bilinearTensorRank (multiplicationTensor (fun _ => (-1 : R)) n) ≤
    (((9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10).toNat)

/-- The `O(N log N)` form, with the explicit constant `5`: the rank of
the multiplication and of the commutator is at most `5 n 2^n`. -/
abbrev RingTensorRanksQuasilinear : Prop := IsUnit (2 : R) → ∀ n : ℕ, 1 ≤ n →
  bilinearTensorRank (multiplicationTensor (fun _ => (-1 : R)) n) ≤ 5 * n * 2 ^ n ∧
  bilinearTensorRank (commutatorTensor (R := R) n) ≤ 5 * n * 2 ^ n

/-- Flattening at the unit: a decomposition of the multiplication of the
unital algebra `A_n` has at least `N` terms, over every nonzero
commutative ring. -/
abbrev MultiplicationRankLowerBound [Nontrivial R] : Prop := ∀ n r : ℕ,
  HasBilinearRankAtMost (R := R) (multiply (fun _ => (-1 : R)) n) r → 2 ^ n ≤ r

/-- The multiplication tensor of `A_n` has rank at least `N`. -/
abbrev MultiplicationTensorRankLowerBound [Nontrivial R] : Prop := ∀ n : ℕ,
  2 ^ n ≤ bilinearTensorRank (multiplicationTensor (fun _ => (-1 : R)) n)

/-- Flattening at the output: for `n ≥ 2` the commutators span the
`(N - 1)`-dimensional imaginary subspace, so a decomposition of the
commutator over a field of characteristic other than two has at least
`N - 1` terms. -/
abbrev CommutatorRankLowerBound (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → ∀ n : ℕ, 2 ≤ n → ∀ r : ℕ,
    HasBilinearRankAtMost (R := F) (cdCommutator (R := F) n) r → 2 ^ n - 1 ≤ r

/-- The commutator tensor of `A_n` has rank at least `N - 1` for `n ≥ 2`. -/
abbrev CommutatorTensorRankLowerBound (F : Type u) [Field F] : Prop :=
  ringChar F ≠ 2 → ∀ n : ℕ, 2 ≤ n → 2 ^ n - 1 ≤ bilinearTensorRank (commutatorTensor (R := F) n)

end Statements
end MachineProofs.CayleyDicksonOperations
