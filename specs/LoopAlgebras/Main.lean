module

public import specs.LoopAlgebras.Basic
public import specs.Arithmetic.Programs

/-!
# Loop algebra multiplication algorithm and its full resource claim

Source: `sources/quasilinear-loop-algebras/main.tex`, Algorithm
`alg:loop`, Proposition `prop:loop-correctness`, and Theorem A
(`thm:main-a`). `N = 2^n` throughout.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

/-- Section 2 and Algorithm `alg:loop`: the Walsh–Hadamard transform
in recursive butterfly form. Its base case is the one-coordinate identity. -/
def hadamard : (n : ℕ) → CayleyDickson.Coordinates R n → CayleyDickson.Coordinates R n
  | 0, x => x
  | n + 1, x => CayleyDickson.pair
      (hadamard n (CayleyDickson.left x + CayleyDickson.right x))
      (hadamard n (CayleyDickson.left x - CayleyDickson.right x))

/-- Algorithm `alg:loop`: the coordinatewise product `⊙` after the
Hadamard transform, as distinct from XOR or Cayley–Dickson multiplication. -/
def coordinateProduct (n : ℕ) (x y : CayleyDickson.Coordinates R n) :
    CayleyDickson.Coordinates R n := fun i => x i * y i

/-- Algorithm `alg:loop`: compute `f` by two forward transforms,
coordinatewise multiplication, and an inverse transform. Since `N=2^n`,
the normalization `N⁻¹` equals `half^n`. -/
def hadamardProduct (half : R) (n : ℕ) (c c' : CayleyDickson.Coordinates R n) :
    CayleyDickson.Coordinates R n :=
  (half ^ n) • hadamard n (coordinateProduct n (hadamard n c) (hadamard n c'))

/-- Algorithm `alg:loop` in full, parameterized by its Cayley–Dickson
multiplication subroutine `M`. The inputs to `M` are the difference
coordinates `d,d'`; the returned pair is recombined with `f` by the
inverse decomposition map. -/
def loopAlgorithm (half : R) (n : ℕ)
    (M : CayleyDickson.Coordinates R n → CayleyDickson.Coordinates R n →
      CayleyDickson.Coordinates R n)
    (x y : LoopCoordinates R n) : LoopCoordinates R n :=
  joinCoordinates half
    (hadamardProduct half n (quotientCoordinates x) (quotientCoordinates y))
    (M (evaluationCoordinates x) (evaluationCoordinates y))

namespace Statements

/-- The Hadamard transform is additive; this is used in the proof of
the standard transform-square identity. -/
abbrev HadamardAdd : Prop := ∀ (n : ℕ) (x y : CayleyDickson.Coordinates R n),
  hadamard n (x + y) = hadamard n x + hadamard n y

/-- The Hadamard transform commutes with fixed coefficient scaling. -/
abbrev HadamardSMul : Prop := ∀ (n : ℕ) (r : R) (x : CayleyDickson.Coordinates R n),
  hadamard n (r • x) = r • hadamard n x

/-- The Hadamard transform preserves differences. -/
abbrev HadamardSub : Prop := ∀ (n : ℕ) (x y : CayleyDickson.Coordinates R n),
  hadamard n (x - y) = hadamard n x - hadamard n y

/-- The standard Hadamard inverse identity used in Algorithm `alg:loop`. -/
abbrev HadamardSquare : Prop := ∀ (n : ℕ) (x : CayleyDickson.Coordinates R n),
  hadamard n (hadamard n x) = ((2 : R) ^ n) • x

/-- Section 2's transform isomorphism `R[C₂^n] ≅ R^N`: it maps XOR
convolution to coordinatewise multiplication. -/
abbrev HadamardConvolution : Prop := ∀ (n : ℕ) (x y : CayleyDickson.Coordinates R n),
  hadamard n (xorProduct n x y) = coordinateProduct n (hadamard n x) (hadamard n y)

/-- Algorithm `alg:loop`: its transform step computes exactly the
product in the quotient group algebra. -/
abbrev HadamardProductCorrect (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (x y : CayleyDickson.Coordinates R n),
    hadamardProduct half n x y = xorProduct n x y

/-- Proposition `prop:loop-correctness`, correctness assertion, with
the specification required of the called Cayley–Dickson routine explicit. -/
abbrev LoopAlgorithmCorrect (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (M : CayleyDickson.Coordinates R n → CayleyDickson.Coordinates R n →
    CayleyDickson.Coordinates R n),
    (∀ d d', M d d' = CayleyDickson.multiply (fun _ => (-1 : R)) n d d') →
    ∀ x y : LoopCoordinates R n, loopAlgorithm half n M x y = loopProduct n x y

/-- Theorem A (`thm:main-a`) in full. Inputs and outputs have `2N`
coordinates each, indexed by signed basis elements. The program's
time and workspace constants are independent of the level and inputs.
The only coefficient-ring hypothesis is invertibility of two. -/
abbrev QuasilinearLoopMultiplication : Prop := IsUnit (2 : R) →
  ∃ C_time C_space : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ p : Arithmetic.Program R (Bool × SignedIndex n) (SignedIndex n),
      p.Computes (fun input => loopProduct n
        (fun i => input (false, i)) (fun i => input (true, i))) ∧
      p.cost ≤ C_time * n * 2 ^ n ∧ p.auxiliaryStorage ≤ C_space * 2 ^ n

end Statements
end MachineProofs.LoopAlgebras
