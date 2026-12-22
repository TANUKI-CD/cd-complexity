module

public import specs.LoopAlgebras.UniformSchedules
public import specs.LoopAlgebras.CentralAlgorithm
public import specs.Arithmetic.Counts

/-!
# Exact operation types, product separation and the main algorithms

Source: `sources/quasilinear-loop-algebras/main.tex`, Theorems
`thm:main-a` and `thm:main-b`, Propositions `prop:loop-correctness`
and `prop:central-correctness`, their proofs, and the two product
counts stated after them.

The cost proof of Proposition `prop:loop-correctness` counts `6N`
additions and subtractions and `2N` halvings for the changes of
coordinates, and `3nN` additions and subtractions, `N` multiplications
and `N` multiplications by `N^{-1}` for the transform step. The
statements below give these counts for the compiled program of
Algorithm `alg:loop` (`loopProgram`), its separated products, and
the main theorems with the program of the algorithm itself.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras.Statements

open Arithmetic
universe u
variable {R : Type u} [CommRing R]

/-- The cost proof of Proposition `prop:loop-correctness`, by phase:
forming `c, d, c', d'` uses `4N` additions and subtractions, forming
`f` uses `3nN` additions and subtractions, `N` multiplications and
`N` multiplications by `N^{-1}`, and forming the returned coefficients
uses `2N` additions and subtractions and `2N` halvings. -/
abbrev LoopPhaseTypeCounts : Prop := ∀ (n : ℕ) (p : Program R (Bool × Index n) (Index n)),
  Schedule.variableProducts (loopPrepare n p) = 0 ∧ Schedule.additions (loopPrepare n p) = 4 * 2 ^ n ∧
    Schedule.fixedScalarProducts (loopPrepare n p) = 0 ∧
  Schedule.variableProducts (loopXorCall n p) = 2 ^ n ∧
    Schedule.additions (loopXorCall n p) = 3 * n * 2 ^ n ∧
    Schedule.fixedScalarProducts (loopXorCall n p) = 2 ^ n ∧
  Schedule.variableProducts (loopCombine n p) = 0 ∧ Schedule.additions (loopCombine n p) = 2 * 2 ^ n ∧
    Schedule.fixedScalarProducts (loopCombine n p) = 0 ∧
  Schedule.variableProducts (loopScale n p) = 0 ∧ Schedule.additions (loopScale n p) = 0 ∧
    Schedule.fixedScalarProducts (loopScale n p) = 2 * 2 ^ n

/-- Proposition `prop:loop-correctness`, operation types: Algorithm
`alg:loop` uses `p_n + N` multiplications of two input-dependent
quantities, `ℓ`-type additions `+ 3nN + 6N`, and fixed-scalar
multiplications `+ 3N` beyond those of the called schedule. -/
abbrev LoopProgramTypeCounts : Prop := ∀ (half : R) (n : ℕ) (p : Program R (Bool × Index n) (Index n)),
  (loopProgram half n p).variableProducts = p.variableProducts + 2 ^ n ∧
  (loopProgram half n p).additions = p.additions + 3 * n * 2 ^ n + 6 * 2 ^ n ∧
  (loopProgram half n p).fixedScalarProducts = p.fixedScalarProducts + 3 * 2 ^ n

/-- The transform step of Algorithm `alg:loop` multiplies only the two
saved transforms: from any register state whose two input arrays are
`R`-linear in `x` and in `y` respectively, every multiplication of the
expanded XOR-convolution schedule multiplies a linear form in `x` by a
linear form in `y`. -/
abbrev XorScheduleSeparatedFrom : Prop := ∀ (n : ℕ) (c : R) (α : Type)
  (states : (α → R) → (α → R) → ((Bool × Index n) ⊕ XorRegisters n) → R)
  (A B : (α → R) →ₗ[R] (Index n → R)),
  (∀ (x y : α → R) (j : Index n), states x y (.inl (false, j)) = A x j ∧
    states x y (.inl (true, j)) = B y j) →
  Schedule.SeparatedFrom (fun _ : Fin 1 => c) (xorSchedule n) states

/-- Proposition `prop:loop-correctness`, last assertion: if the called
schedule has separated products, so has Algorithm `alg:loop`: each
multiplication of two input-dependent quantities is the product of an
`R`-linear form in the coordinates of `x` with one in those of `y`. -/
abbrev LoopProgramSeparated : Prop := ∀ (half : R) (n : ℕ) (p : Program R (Bool × Index n) (Index n)),
  p.SeparatedProducts → (loopProgram half n p).SeparatedProducts

/-- Theorem `thm:main-a` with Algorithm `alg:loop` itself: there are
constants such that for `n ≥ 1` the compiled Algorithm `alg:loop`,
calling a scalar schedule `E_n` of Theorem `thm:schedule` with the
choices of Remark `rem:products`, computes multiplication in `R[Q_n]`
with `O(N log N)` operations and `O(N)` auxiliary coefficients. Its
`N + p_n = N + (9n-15)2^(n-1)+10` multiplications of two
input-dependent quantities are separated. -/
abbrev LoopAlgorithmQuasilinear : Prop := IsUnit (2 : R) →
  ∃ C_time C_space : ℕ, ∀ half : R, half * 2 = 1 → ∀ n : ℕ, 1 ≤ n →
    ∃ P : Program R (Bool × Index n) (Index n), IsScalarSchedule P ∧
      (loopProgram half n P).Computes (fun input => loopProduct n
        (fun i => input (false, i)) (fun i => input (true, i))) ∧
      (loopProgram half n P).cost ≤ C_time * n * 2 ^ n ∧
      (loopProgram half n P).auxiliaryStorage ≤ C_space * 2 ^ n ∧
      (loopProgram half n P).SeparatedProducts ∧
      ((loopProgram half n P).variableProducts : ℤ) = 2 ^ n + ((9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10)

/-- Proposition `prop:central-correctness`, product count: Algorithm
`alg:central` performs `D + p_n p_m` multiplications of two
input-dependent quantities. -/
abbrev CentralProgramProducts : Prop := ∀ (half : R) (n m : ℕ)
  (p : Program R (Bool × Index n) (Index n)) (q : Program R (Bool × Index m) (Index m)),
  (centralProgram half n m p q).variableProducts = 2 ^ n * 2 ^ m + p.variableProducts * q.variableProducts

/-- Proposition `prop:central-correctness`, last assertion: if the two
called schedules have separated products and the inner one computes the
product of `A_m`, each of the `D + p_n p_m` multiplications of
Algorithm `alg:central` multiplies an `R`-linear form in the coordinates
of `x` by one in those of `y`. -/
abbrev CentralProgramSeparated : Prop := ∀ (half : R) (n m : ℕ)
  (p : Program R (Bool × Index n) (Index n)) (q : Program R (Bool × Index m) (Index m)),
  p.SeparatedProducts → q.SeparatedProducts →
  q.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) m
    (fun i => input (false, i)) (fun i => input (true, i))) →
  (centralProgram half n m p q).SeparatedProducts

/-- Theorem `thm:main-b` with Algorithm `alg:central` itself: there are
constants such that for `n, m ≥ 1` the compiled Algorithm `alg:central`,
calling scalar schedules `E_n` and `E_m`, computes multiplication in
`R[Q_n * Q_m]` with `O(D log N_n log N_m)` operations and `O(D)`
auxiliary coefficients, using
`D + ((9n-15)2^(n-1)+10)((9m-15)2^(m-1)+10)` separated
multiplications of two input-dependent quantities. -/
abbrev CentralAlgorithmQuasilinear : Prop := IsUnit (2 : R) →
  ∃ C_time C_space : ℕ, ∀ half : R, half * 2 = 1 → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    ∃ (P : Program R (Bool × Index n) (Index n)) (Q : Program R (Bool × Index m) (Index m)),
      IsScalarSchedule P ∧ IsScalarSchedule Q ∧
      (centralProgram half n m P Q).Computes (fun input => centralLoopProduct n m
        (fun i => input (false, i)) (fun i => input (true, i))) ∧
      (centralProgram half n m P Q).cost ≤ C_time * n * m * (2 ^ n * 2 ^ m) ∧
      (centralProgram half n m P Q).auxiliaryStorage ≤ C_space * (2 ^ n * 2 ^ m) ∧
      (centralProgram half n m P Q).SeparatedProducts ∧
      ((centralProgram half n m P Q).variableProducts : ℤ) = 2 ^ n * 2 ^ m +
        ((9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10) * ((9 * (m : ℤ) - 15) * 2 ^ (m - 1) + 10)

end MachineProofs.LoopAlgebras.Statements
