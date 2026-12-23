module

public import specs.CayleyDicksonOperations.Operations
public import specs.CayleyDicksonOperations.Ranks
public import specs.LoopAlgebras.AlgorithmResources
public import specs.LoopAlgebras.BilinearComplexity
public import specs.LoopAlgebras.HadamardSchedule

/-!
# Operations on the Cayley–Dickson loop algebras

Sources: `sources/quasilinear-loop-algebras/main.tex` (arXiv v1), Theorem A
(`thm:main-a`), Theorem 3.2 (`thm:decomposition`), Algorithm 3.3
(`alg:loop`), Proposition 3.4 (`prop:loop-correctness`) and Proposition
3.5 (`prop:loop-rank`); `sources/2609.11588/main.tex` (arXiv 2609.11588
v5), Corollary 4.4 (`cor:field-real`) and Theorem A.2 (`thm:real-counts`).

When two is invertible, Theorem 3.2 decomposes `R[Q_n]` as `R[C₂ⁿ] × A_n`
by the maps `κ` and `ε`, and the Hadamard transform identifies `R[C₂ⁿ]`
with `R^N` under coordinatewise multiplication. The first factor is
commutative and associative, so the commutator and the associator of
`R[Q_n]` live entirely in the second factor: their `κ`-coordinates
vanish and their `ε`-coordinates are the commutator and the associator
of `A_n`. Their programs therefore form `ε` of the inputs, run the
`A_n` program and spread the result with the inverse map. Squaring needs
the squares in both factors, and in `R^N` these are `N` coordinate
products between two Hadamard transforms.

Over a field of characteristic other than two the decomposition is
also an equivalence of bilinear maps, so the commutator of `R[Q_n]` and
that of `A_n` have the same tensor rank.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDicksonOperations

open Arithmetic CayleyDickson LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

/-- The catalogue's commutator `[x,y] := xy - yx` in `R[Q_n]`. -/
def loopCommutator (n : ℕ) (x y : LoopCoordinates R n) : LoopCoordinates R n :=
  loopProduct n x y - loopProduct n y x

/-- The catalogue's associator `(x,y,z) := (xy)z - x(yz)` in `R[Q_n]`. -/
def loopAssociator (n : ℕ) (x y z : LoopCoordinates R n) : LoopCoordinates R n :=
  loopProduct n (loopProduct n x y) z - loopProduct n x (loopProduct n y z)

/-- The catalogue's squaring `x² := xx` in `R[Q_n]`. -/
def loopSquare (n : ℕ) (x : LoopCoordinates R n) : LoopCoordinates R n :=
  loopProduct n x x

/-- The structure-constant tensor of the multiplication of `R[Q_n]`. -/
noncomputable def loopMultiplicationTensor (n : ℕ) :
    BilinearTensor R (LoopCoordinates R n) (LoopCoordinates R n) (LoopCoordinates R n) :=
  coordinateBilinearTensor (loopProduct (R := R) n)

/-- The structure-constant tensor of the commutator of `R[Q_n]`. -/
noncomputable def loopCommutatorTensor (n : ℕ) :
    BilinearTensor R (LoopCoordinates R n) (LoopCoordinates R n) (LoopCoordinates R n) :=
  coordinateBilinearTensor (loopCommutator (R := R) n)

/-- The `N - 1` nonunit coordinates of `ε(x)` and of `ε(y)`: two
subtractions per coordinate, and zero in the unit coordinate. -/
noncomputable def loopImaginaryDifferenceProgram (n : ℕ) :
    Program R (Bool × SignedIndex n) (Bool × (Fin n → Bool)) :=
  tabulateProgram 1 (fun _ => 0) (fun j =>
    if j.2 = (fun _ => false) then .constant 0 else .subtract (j.1, (false, j.2)) (j.1, (true, j.2)))

/-- The nonunit coordinates of `ε(x)` and `ε(y)`, stored without the
unit coordinate. -/
noncomputable def loopNonunitDifferenceProgram (n : ℕ) :
    Program R (Bool × SignedIndex n) (Bool × NonunitIndex n) :=
  tabulateProgram 0 Fin.elim0 (fun j => .subtract (j.1, (false, j.2.val)) (j.1, (true, j.2.val)))

/-- Spread an imaginary value `w` of `A_n` to `[e_q] ↦ w_q`,
`[-e_q] ↦ -w_q`. Copies and free sign changes only. -/
noncomputable def loopSpreadProgram (n : ℕ) : Program R (Fin n → Bool) (SignedIndex n) :=
  tabulateProgram 2 ![0, -1] (fun j =>
    if j.2 = (fun _ => false) then .constant 0 else if j.1 then .scale 1 j.2 else .copy j.2)

/-- Spread a nonunit array in the same way. -/
noncomputable def loopNonunitSpreadProgram (n : ℕ) : Program R (NonunitIndex n) (SignedIndex n) :=
  tabulateProgram 2 ![0, -1] (fun j =>
    if h : j.2 = (fun _ => false) then .constant 0
    else if j.1 then .scale 1 ⟨j.2, h⟩ else .copy ⟨j.2, h⟩)

/-- The commutator of `R[Q_n]` from a multiplication program of `A_n`:
`[x,y]_(±e_q) = ±Im(Im(εx)Im(εy))_q`. -/
noncomputable def loopCommutatorProgram (n : ℕ)
    (p : Program R (Bool × (Fin n → Bool)) (Fin n → Bool)) :
    Program R (Bool × SignedIndex n) (SignedIndex n) :=
  composeProgram (composeProgram (loopImaginaryDifferenceProgram n) p) (loopSpreadProgram n)

/-- The commutator of `R[Q_n]` from an alternating-product program of
`A_n`: `[x,y]_(±e_q) = ±(Im(εx) × Im(εy))_q`. -/
noncomputable def loopKernelCommutatorProgram (n : ℕ) (k : PackedRootProgram R n) :
    Program R (Bool × SignedIndex n) (SignedIndex n) :=
  composeProgram (composeProgram (loopNonunitDifferenceProgram n) k) (loopNonunitSpreadProgram n)

/-- `ε` of the three inputs of the associator. -/
noncomputable def loopTripleDifferenceProgram (n : ℕ) :
    Program R (Fin 3 × SignedIndex n) (Fin 3 × (Fin n → Bool)) :=
  tabulateProgram 0 Fin.elim0 (fun j => .subtract (j.1, (false, j.2)) (j.1, (true, j.2)))

/-- Multiply every coordinate by the stored constant `c`. -/
noncomputable def scaleProgram (n : ℕ) (c : R) : Program R (Fin n → Bool) (Fin n → Bool) :=
  tabulateProgram 1 (fun _ => c) (fun i => .scale 0 i)

/-- Spread a full value `w` of `A_n` to `[e_q] ↦ w_q`, `[-e_q] ↦ -w_q`. -/
noncomputable def loopFullSpreadProgram (n : ℕ) : Program R (Fin n → Bool) (SignedIndex n) :=
  tabulateProgram 1 (fun _ => -1) (fun j => if j.1 then .scale 0 j.2 else .copy j.2)

/-- The associator of `R[Q_n]` from a multiplication program of `A_n`:
`(x,y,z)_(±e_q) = ±(1/2)(εx,εy,εz)_q`. -/
noncomputable def loopAssociatorProgram (half : R) (n : ℕ)
    (p : Program R (Bool × (Fin n → Bool)) (Fin n → Bool)) :
    Program R (Fin 3 × SignedIndex n) (SignedIndex n) :=
  composeProgram (composeProgram (composeProgram (loopTripleDifferenceProgram n)
    (associatorProgram n p)) (scaleProgram n half)) (loopFullSpreadProgram n)

/-- `c = κ(x)` and `d = ε(x)` of one loop element. -/
noncomputable def loopSplitProgram (n : ℕ) : Program R (SignedIndex n) (Bool × (Fin n → Bool)) :=
  tabulateProgram 0 Fin.elim0 (fun j =>
    if j.1 then .subtract (false, j.2) (true, j.2) else .add (false, j.2) (true, j.2))

/-- Copy one of the two arrays of a pair layout. -/
noncomputable def pairComponentProgram (side : Bool) (n : ℕ) :
    Program R (Bool × (Fin n → Bool)) (Fin n → Bool) :=
  tabulateProgram 0 Fin.elim0 (fun i => .copy (side, i))

/-- Coordinatewise squares in `R^N`. -/
noncomputable def pointwiseSquareProgram (n : ℕ) : Program R (Fin n → Bool) (Fin n → Bool) :=
  tabulateProgram 0 Fin.elim0 (fun i => .multiply i i)

/-- `f/2 = 2^(-n-1) H(Hc ⊙ Hc)`, half the square of `c` in `R[C₂ⁿ]`. -/
noncomputable def loopGroupSquareProgram (half : R) (n : ℕ) :
    Program R (Bool × (Fin n → Bool)) (Fin n → Bool) :=
  composeProgram (composeProgram (composeProgram (composeProgram (pairComponentProgram false n)
    (hadProgram R n)) (pointwiseSquareProgram n)) (hadProgram R n)) (scaleProgram n (half ^ (n + 1)))

/-- `g/2 = d²/2`, half the square of `d` in `A_n`. -/
noncomputable def loopAlgebraSquareProgram (half : R) (n : ℕ) :
    Program R (Bool × (Fin n → Bool)) (Fin n → Bool) :=
  composeProgram (composeProgram (pairComponentProgram true n) (squaringProgram n))
    (scaleProgram n half)

/-- Recombine `[e_q] ↦ f_q/2 + g_q/2` and `[-e_q] ↦ f_q/2 - g_q/2`. -/
noncomputable def loopCombineProgram (n : ℕ) :
    Program R ((Fin n → Bool) ⊕ (Fin n → Bool)) (SignedIndex n) :=
  tabulateProgram 0 Fin.elim0 (fun j =>
    if j.1 then .subtract (.inl j.2) (.inr j.2) else .add (.inl j.2) (.inr j.2))

/-- Squaring in `R[Q_n]` through its decomposition. -/
noncomputable def loopSquaringProgram (half : R) (n : ℕ) :
    Program R (SignedIndex n) (SignedIndex n) :=
  composeProgram (composeProgram (loopSplitProgram n)
    (joinProgram (loopGroupSquareProgram half n) (loopAlgebraSquareProgram half n)))
    (loopCombineProgram n)

namespace Statements

/-- The group algebra `R[C₂ⁿ]` is commutative. -/
abbrev XorProductCommutative : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  xorProduct n x y = xorProduct n y x

/-- The group algebra `R[C₂ⁿ]` is associative; with two invertible this
follows from its Hadamard diagonalization. -/
abbrev XorProductAssociative (half : R) : Prop := half * 2 = 1 → ∀ (n : ℕ) (x y z : Coordinates R n),
  xorProduct n (xorProduct n x y) z = xorProduct n x (xorProduct n y z)

/-- Theorem 3.2: the commutator of `R[Q_n]` is the inverse decomposition
of `(0, [εx, εy])`. -/
abbrev LoopCommutatorDecomposition (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (x y : LoopCoordinates R n),
    loopCommutator n x y = joinCoordinates half 0
      (cdCommutator n (evaluationCoordinates x) (evaluationCoordinates y))

/-- Theorem 3.2: the associator of `R[Q_n]` is the inverse decomposition
of `(0, (εx, εy, εz))`. -/
abbrev LoopAssociatorDecomposition (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (x y z : LoopCoordinates R n),
    loopAssociator n x y z = joinCoordinates half 0
      (cdAssociator n (evaluationCoordinates x) (evaluationCoordinates y) (evaluationCoordinates z))

/-- Theorem 3.2: the square in `R[Q_n]` is the inverse decomposition of
`((κx)², (εx)²)`. -/
abbrev LoopSquareDecomposition (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (x : LoopCoordinates R n),
    loopSquare n x = joinCoordinates half (xorProduct n (quotientCoordinates x) (quotientCoordinates x))
      (cdSquare n (evaluationCoordinates x))

/-- The loop commutator from a multiplication program of `A_n`, with
`2(N - 1)` subtractions beyond it. -/
abbrev LoopCommutatorProgramCounts (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (p : Program R (Bool × (Fin n → Bool)) (Fin n → Bool)), ComputesMultiplication n p →
    (loopCommutatorProgram n p).Computes (fun input =>
      loopCommutator n (fun a => input (false, a)) (fun a => input (true, a))) ∧
    (loopCommutatorProgram n p).fineCost = p.fineCost + 2 * (2 ^ n - 1)

/-- The loop commutator from an alternating-product program of `A_n`,
with `2(N - 1)` subtractions beyond it. -/
abbrev LoopKernelCommutatorProgramCounts (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (k : PackedRootProgram R n),
    (∀ input, insertNonunit n (k.run input) =
      alternating (fun _ => (-1 : R)) half n
        (insertNonunit n (fun i => input (false, i))) (insertNonunit n (fun i => input (true, i)))) →
    (loopKernelCommutatorProgram n k).Computes (fun input =>
      loopCommutator n (fun a => input (false, a)) (fun a => input (true, a))) ∧
    (loopKernelCommutatorProgram n k).fineCost = k.fineCost + 2 * (2 ^ n - 1)

/-- The loop associator from a multiplication program of `A_n`: `3N`
subtractions, the associator of `A_n`, and `N` halvings. -/
abbrev LoopAssociatorProgramCounts (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (p : Program R (Bool × (Fin n → Bool)) (Fin n → Bool)), ComputesMultiplication n p →
    (loopAssociatorProgram half n p).Computes (fun input : Fin 3 × SignedIndex n → R =>
      loopAssociator n (fun a => input (0, a)) (fun a => input (1, a)) (fun a => input (2, a))) ∧
    (loopAssociatorProgram half n p).fineCost =
      4 * p.fineCost + 4 * 2 ^ n + 2 ^ n * fineScalarCost half

/-- Squaring in `R[Q_n]` with at most `(2n + 10)N - 1` operations: `2N`
for `κ` and `ε`, two Hadamard transforms with `nN` additions each, `N`
coordinate squares, `3N - 1` for the square in `A_n`, `2N` halvings and
`2N` for the recombination. -/
abbrev LoopSquaringProgramCounts (half : R) : Prop := half * 2 = 1 → ∀ n : ℕ,
  (loopSquaringProgram half n).Computes (loopSquare n) ∧
  (loopSquaringProgram half n).fineCost ≤ (2 * n + 10) * 2 ^ n - 1

/-- Loop commutator over the reals, through the alternating-product
kernel of Theorem A.2: `15`, `91`, and `(240n - 647)2^(n-4) + 43` for
`n ≥ 4`. -/
abbrev RealLoopCommutatorOperations : Prop :=
  OperationsAtMost (R := ℝ)
    (fun input => loopCommutator 2 (fun a => input (false, a)) (fun a => input (true, a))) 15 ∧
  OperationsAtMost (R := ℝ)
    (fun input => loopCommutator 3 (fun a => input (false, a)) (fun a => input (true, a))) 91 ∧
  ∀ n : ℕ, 4 ≤ n → OperationsAtMost (R := ℝ)
    (fun input => loopCommutator n (fun a => input (false, a)) (fun a => input (true, a)))
    ((240 * n - 647) * 2 ^ (n - 4) + 43)

/-- Loop associator over the reals, with four calls of the real program
of Theorem A.2: `520` at level three and `(960n - 2252)2^(n-4) + 160` for
`n ≥ 4`. -/
abbrev RealLoopAssociatorOperations : Prop :=
  OperationsAtMost (R := ℝ)
    (fun input : Fin 3 × SignedIndex 3 → ℝ =>
      loopAssociator 3 (fun a => input (0, a)) (fun a => input (1, a)) (fun a => input (2, a))) 520 ∧
  ∀ n : ℕ, 4 ≤ n → OperationsAtMost (R := ℝ)
    (fun input : Fin 3 × SignedIndex n → ℝ =>
      loopAssociator n (fun a => input (0, a)) (fun a => input (1, a)) (fun a => input (2, a)))
    ((960 * n - 2252) * 2 ^ (n - 4) + 160)

/-- Theorem A with the scalar schedules: the loop commutator and the loop
associator take `O(N log N)` operations when two is invertible. -/
abbrev LoopOperationsQuasilinear : Prop := IsUnit (2 : R) →
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    OperationsAtMost (R := R)
      (fun input => loopCommutator n (fun a => input (false, a)) (fun a => input (true, a)))
      (C * n * 2 ^ n) ∧
    OperationsAtMost (R := R)
      (fun input : Fin 3 × SignedIndex n → R =>
        loopAssociator n (fun a => input (0, a)) (fun a => input (1, a)) (fun a => input (2, a)))
      (C * n * 2 ^ n)

/-- Loop squaring with at most `(2n + 10)N - 1` operations when two is
invertible. -/
abbrev LoopSquaringOperations : Prop := IsUnit (2 : R) → ∀ n : ℕ,
  OperationsAtMost (R := R) (loopSquare n) ((2 * n + 10) * 2 ^ n - 1)

/-- Numerical tensor rank of the loop multiplication tensor is the least
length of a decomposition into products of linear forms. -/
abbrev LoopMultiplicationTensorRankIff : Prop := ∀ n r : ℕ,
  bilinearTensorRank (loopMultiplicationTensor (R := R) n) ≤ r ↔
    HasBilinearRankAtMost (R := R) (loopProduct (R := R) n) r

/-- The same for the loop commutator tensor. -/
abbrev LoopCommutatorTensorRankIff : Prop := ∀ n r : ℕ,
  bilinearTensorRank (loopCommutatorTensor (R := R) n) ≤ r ↔
    HasBilinearRankAtMost (R := R) (loopCommutator (R := R) n) r

/-- Theorem A and Proposition 3.4: over every commutative ring in which
two is invertible, Algorithm 3.3 with the scalar schedule has
`N + (9n - 15)2^(n-1) + 10 = (9n - 13)2^(n-1) + 10` separated products,
so this bounds the tensor rank of `R[Q_n]`; in particular it is at most
`5n2^n`. -/
abbrev RingLoopMultiplicationTensorRank : Prop := IsUnit (2 : R) → ∀ n : ℕ, 1 ≤ n →
  bilinearTensorRank (loopMultiplicationTensor (R := R) n) ≤
    (((9 * (n : ℤ) - 13) * 2 ^ (n - 1) + 10).toNat) ∧
  bilinearTensorRank (loopMultiplicationTensor (R := R) n) ≤ 5 * n * 2 ^ n

/-- Proposition 3.5 and Corollary 4.4 over the reals:
`R_ℝ(ℝ[Q_n]) = N + R_ℝ(A_n) ≤ (9n - 13)2^(n-1) + 10` for `n ≥ 1`. -/
abbrev RealLoopMultiplicationTensorRank : Prop := ∀ n : ℕ, 1 ≤ n →
  bilinearTensorRank (loopMultiplicationTensor (R := ℝ) n) ≤
    (((9 * (n : ℤ) - 13) * 2 ^ (n - 1) + 10).toNat)

/-- Theorem 3.2 for the commutator: when two is invertible, the
commutators of `R[Q_n]` and of `A_n` have decompositions of the same
lengths. -/
abbrev LoopCommutatorRankEquivalence (half : R) : Prop := half * 2 = 1 → ∀ n r : ℕ,
  HasBilinearRankAtMost (R := R) (loopCommutator (R := R) n) r ↔
    HasBilinearRankAtMost (R := R) (cdCommutator (R := R) n) r

/-- The commutator tensors of `R[Q_n]` and of `A_n` have equal rank when
two is invertible. -/
abbrev LoopCommutatorTensorRankEq : Prop := IsUnit (2 : R) → ∀ n : ℕ,
  bilinearTensorRank (loopCommutatorTensor (R := R) n) =
    bilinearTensorRank (commutatorTensor (R := R) n)

/-- Theorem 3.2 and the Hadamard isomorphism over a ring: when two is
invertible, a decomposition of the product of `A_n` with `r` terms gives
one of the product of `R[Q_n]` with `N + r` terms, the `N` coordinate
products of `R^N` being the others. This is the upper half of
Proposition 3.5 without a field hypothesis. -/
abbrev LoopRankFromCD (half : R) : Prop := half * 2 = 1 → ∀ n r : ℕ,
  HasBilinearRankAtMost (R := R) (multiply (fun _ => (-1 : R)) n) r →
    HasBilinearRankAtMost (R := R) (loopProduct (R := R) n) (2 ^ n + r)

/-- Flattening at the unit `[1]`: a decomposition of the multiplication
of `R[Q_n]` has at least `2N` terms over every nonzero commutative ring. -/
abbrev LoopMultiplicationRankLowerBound [Nontrivial R] : Prop := ∀ n r : ℕ,
  HasBilinearRankAtMost (R := R) (loopProduct (R := R) n) r → 2 * 2 ^ n ≤ r

end Statements
end MachineProofs.CayleyDicksonOperations
