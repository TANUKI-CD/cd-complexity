module

public import specs.CayleyDicksonOperations.Programs
public import specs.«2609.11588».StandardBenchmark
public import specs.«2609.11588».DirectBenchmark
public import specs.LoopAlgebras.ScalarSchedule

/-!
# Total operations of the Cayley–Dickson operations

Sources: `sources/2609.11588/main.tex` (arXiv 2609.11588 v5), Theorem 1.1
(`thm:intro-main`), Corollary 4.2 (`cor:quasilinear`), Theorem A.2
(`thm:real-counts`) and Proposition A.3 (`prop:direct-cc-counts`, the
direct evaluation); `sources/quasilinear-loop-algebras/main.tex` (v1),
Theorem 2.1 (`thm:schedule`), whose scalar schedules give a multiplication
program over every commutative ring in which two is invertible.

`OperationsAtMost f c` is an upper bound in the catalogue model of
straight-line programs: some actual program computes `f` at every input
and has fine cost at most `c`. The fine cost charges one for each addition,
subtraction, product of two wires and multiplication by a fixed constant
other than `0`, `1` and `-1`; copies, constant loads and sign changes are
free. Binary operations read `x` from the input array `false` and `y` from
`true`; the associator reads `x`, `y`, `z` from the arrays `0`, `1`, `2`.

The real counts use the complete real program of Theorem A.2 and its
alternating-product kernel. The commutator uses only the kernel, since
`[x,y] = 2(x_v × y_v)`, and so it saves the scalar-imaginary
reconstruction of the full product.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDicksonOperations

open Arithmetic CayleyDickson
universe u

/-- Some program computes `f` with at most `c` charged operations. -/
def OperationsAtMost {R : Type u} [CommRing R] {ι ο : Type} [DecidableEq ι] [DecidableEq ο]
    (f : (ι → R) → (ο → R)) (c : ℕ) : Prop :=
  ∃ p : Program R ι ο, p.Computes f ∧ p.fineCost ≤ c

namespace Statements

variable {R : Type u} [CommRing R]

/-- Conjugation costs no operation over every commutative ring. -/
abbrev ConjugationOperations : Prop := ∀ n : ℕ,
  OperationsAtMost (R := R) (conjugate n) 0

/-- The norm `N(x) = Σ x_i²` with `N` products and `N - 1` additions,
over every commutative ring. -/
abbrev NormOperations : Prop := ∀ n : ℕ,
  OperationsAtMost (R := R) (fun x (_ : Unit) => cdNorm n x) (2 * 2 ^ n - 1)

/-- Squaring `x² = 2x_0x - N(x)` with `3N - 1` operations, over every
commutative ring. -/
abbrev SquaringOperations : Prop := ∀ n : ℕ,
  OperationsAtMost (R := R) (cdSquare n) (3 * 2 ^ n - 1)

/-- The commutator over every commutative ring, from the direct
multiplication with `2N² - N` operations and `N - 1` doublings. -/
abbrev CommutatorOperationsDirect : Prop := ∀ n : ℕ,
  OperationsAtMost (R := R)
    (fun input => cdCommutator n (fun i => input (false, i)) (fun i => input (true, i)))
    (2 * (2 ^ n) ^ 2 - 1)

/-- The associator over every commutative ring, from four direct
multiplications and `N` subtractions. -/
abbrev AssociatorOperationsDirect : Prop := ∀ n : ℕ,
  OperationsAtMost (R := R)
    (fun input : Fin 3 × (Fin n → Bool) → R => cdAssociator n (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i)))
    (4 * (2 * (2 ^ n) ^ 2 - 2 ^ n) + 2 ^ n)

/-- Theorem 1.1 with the scalar schedules of the loop paper's Theorem 2.1:
when two is invertible the commutator takes `O(N log N)` operations. -/
abbrev CommutatorOperationsQuasilinear : Prop := IsUnit (2 : R) →
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → OperationsAtMost (R := R)
    (fun input => cdCommutator n (fun i => input (false, i)) (fun i => input (true, i)))
    (C * n * 2 ^ n)

/-- The same for the associator, with four multiplications. -/
abbrev AssociatorOperationsQuasilinear : Prop := IsUnit (2 : R) →
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → OperationsAtMost (R := R)
    (fun input : Fin 3 × (Fin n → Bool) → R => cdAssociator n (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i)))
    (C * n * 2 ^ n)

/-- The real alternating-product kernel of Theorem A.2 has fine cost
`(240n - 679)2^(n-4) + 45` for `n ≥ 4`: the real multiplication count
minus the `6(N - 1) + 1` operations of the scalar-imaginary reconstruction. -/
abbrev RealKernelFineCost : Prop := ∀ (choices : StandardComplexKernelChoices) (n : ℕ), 4 ≤ n →
  (standardRealKernelProgram choices n).fineCost = (240 * n - 679) * 2 ^ (n - 4) + 45

/-- The real commutator through the alternating-product kernel:
`(240n - 663)2^(n-4) + 44` operations for `n ≥ 4`, and `12` and `84` at
levels two and three. -/
abbrev RealCommutatorOperations : Prop :=
  OperationsAtMost (R := ℝ)
    (fun input => cdCommutator 2 (fun i => input (false, i)) (fun i => input (true, i))) 12 ∧
  OperationsAtMost (R := ℝ)
    (fun input => cdCommutator 3 (fun i => input (false, i)) (fun i => input (true, i))) 84 ∧
  ∀ n : ℕ, 4 ≤ n → OperationsAtMost (R := ℝ)
    (fun input => cdCommutator n (fun i => input (false, i)) (fun i => input (true, i)))
    ((240 * n - 663) * 2 ^ (n - 4) + 44)

/-- The real associator with four calls of the real program of Theorem A.2:
`(960n - 2316)2^(n-4) + 160` operations for `n ≥ 4`, and `26`, `116` and
`488` at levels one, two and three. -/
abbrev RealAssociatorOperations : Prop :=
  OperationsAtMost (R := ℝ)
    (fun input : Fin 3 × (Fin 1 → Bool) → ℝ => cdAssociator 1 (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i))) 26 ∧
  OperationsAtMost (R := ℝ)
    (fun input : Fin 3 × (Fin 2 → Bool) → ℝ => cdAssociator 2 (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i))) 116 ∧
  OperationsAtMost (R := ℝ)
    (fun input : Fin 3 × (Fin 3 → Bool) → ℝ => cdAssociator 3 (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i))) 488 ∧
  ∀ n : ℕ, 4 ≤ n → OperationsAtMost (R := ℝ)
    (fun input : Fin 3 × (Fin n → Bool) → ℝ => cdAssociator n (fun i => input (0, i)) (fun i => input (1, i)) (fun i => input (2, i)))
    ((960 * n - 2316) * 2 ^ (n - 4) + 160)

/-- Theorem A.2 as an operation bound: real multiplication with
`(240n - 583)2^(n-4) + 40` operations for `n ≥ 4`, and `6`, `28` and `120`
at levels one, two and three. -/
abbrev RealMultiplicationOperations : Prop :=
  OperationsAtMost (R := ℝ)
    (fun input => multiply (fun _ => (-1 : ℝ)) 1 (fun i => input (false, i)) (fun i => input (true, i))) 6 ∧
  OperationsAtMost (R := ℝ)
    (fun input => multiply (fun _ => (-1 : ℝ)) 2 (fun i => input (false, i)) (fun i => input (true, i))) 28 ∧
  OperationsAtMost (R := ℝ)
    (fun input => multiply (fun _ => (-1 : ℝ)) 3 (fun i => input (false, i)) (fun i => input (true, i))) 120 ∧
  ∀ n : ℕ, 4 ≤ n → OperationsAtMost (R := ℝ)
    (fun input => multiply (fun _ => (-1 : ℝ)) n (fun i => input (false, i)) (fun i => input (true, i)))
    ((240 * n - 583) * 2 ^ (n - 4) + 40)

end Statements
end MachineProofs.CayleyDicksonOperations
