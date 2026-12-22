module

public import specs.«2609.11588».Recursion

/-!
# The recursive multiplication algorithm

Source: `sources/2609.11588/main.tex`, Algorithm `alg:multiplication`
and Proposition `prop:correctness`. This file specifies the recursive
kernel over its coefficient ring, including the level-two base case,
and reconstruction of a full product. Scalar extension and recovery
over the smaller base ring are separate operations.

These definitions specify values, not a cost model. Arithmetic and
storage bounds require an evaluation schedule and cannot be inferred
merely from the correctness propositions below.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson
universe u
variable {R : Type u} [CommRing R]

/-- Equation `eq:nonrecursive-map`, read from the coordinate inputs:
`u = left x`, `γ = Re(right x)`, `s = Im(right x)`, and similarly
`v,δ,t` from `y`. The output is `(F, λ+G)` in the paper, embedded in
the doubled coordinate space. The paper's level is `n+1`. -/
def nonrecursive (μ : ℕ → R) (n : ℕ)
    (x y : Coordinates R (n + 1)) : Coordinates R (n + 1) :=
  let u := left x
  let v := left y
  let γ := realPart (right x)
  let δ := realPart (right y)
  let s := imaginaryPart (right x)
  let t := imaginaryPart (right y)
  pair
    (μ (n + 1) • (δ • s - γ • t))
    (scalar n (pairing μ n s v - pairing μ n t u) + δ • u - γ • v)

/-- Algorithm `alg:multiplication`, the linear recombination of the
nonrecursive map and the two recursive outputs `zPlus, zMinus`.
`ρinv` is the inverse square root at the current level. -/
def recombine (μ : ℕ → R) (half ρinv : R) (n : ℕ)
    (x y : Coordinates R (n + 1)) (zPlus zMinus : Coordinates R n) :
    Coordinates R (n + 1) :=
  nonrecursive μ n x y + pair (half • (zPlus + zMinus)) (-(half * ρinv) • (zPlus - zMinus))

/-- Algorithm `alg:multiplication`, the kernel `Cₙ`. `ρ k` and `ρinv k`
are fixed square roots and their inverses, used only for `k ≥ 3`.
The two recursive calls are explicit; no multiplication in a higher
coefficient algebra is silently added at subsequent levels. -/
def recursiveAlternating (μ : ℕ → R) (half : R) (ρ ρinv : ℕ → R) :
    (n : ℕ) → Coordinates R n → Coordinates R n → Coordinates R n
  | 0, _, _ => 0
  | 1, _, _ => 0
  | 2, x, y => nonrecursive μ 1 x y
  | n + 3, x, y =>
      let u := left x
      let v := left y
      let s := imaginaryPart (right x)
      let t := imaginaryPart (right y)
      let zPlus := recursiveAlternating μ half ρ ρinv (n + 2)
        (u + ρ (n + 3) • s) (v + ρ (n + 3) • t)
      let zMinus := recursiveAlternating μ half ρ ρinv (n + 2)
        (u + (-ρ (n + 3)) • s) (v + (-ρ (n + 3)) • t)
      recombine μ half (ρinv (n + 3)) (n + 2) x y zPlus zMinus

/-- Algorithm `alg:multiplication`, the full product `Mₙ`, evaluated
over the coefficient ring. `α,X,β,Y` are the scalar and imaginary parts
of the two inputs. -/
def recursiveMultiply (μ : ℕ → R) (half : R) (ρ ρinv : ℕ → R)
    (n : ℕ) (x y : Coordinates R n) : Coordinates R n :=
  let α := realPart x
  let β := realPart y
  let X := imaginaryPart x
  let Y := imaginaryPart y
  scalar n (α * β - pairing μ n X Y) + α • Y + β • X +
    recursiveAlternating μ half ρ ρinv n X Y

/-- Section 3 coefficient hypotheses needed by this kernel: the
inverse of two, and square roots and their inverses for levels ≥ 3.
The paper assumes the doubling parameters are units, which supplies
the inverse-root condition from its square-root condition. -/
abbrev KernelParameters (μ : ℕ → R) (half : R) (ρ ρinv : ℕ → R) : Prop :=
  half * 2 = 1 ∧ ∀ k : ℕ, 3 ≤ k →
    ρ k * ρ k = μ k ∧ ρ k * ρinv k = 1

namespace Statements

/-- Algorithm `alg:multiplication`, level-two base case: `(F,λ+G)`
is the alternating product because all level-one alternating products vanish. -/
abbrev BaseTwoCorrect (μ : ℕ → R) (half : R) : Prop := half * 2 = 1 →
  ∀ x y : Coordinates R 2, IsImaginary x → IsImaginary y →
    nonrecursive μ 1 x y = alternating μ half 2 x y

/-- Theorem `thm:two-call` applied to the input splitting used by the
algorithm. This is the correctness of a single recombination step
when its two child results are exact. -/
abbrev RecombineCorrect (μ : ℕ → R) (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (ρ ρinv : R) (x y : Coordinates R (n + 1)),
    ρ * ρ = μ (n + 1) → ρ * ρinv = 1 → IsImaginary x → IsImaginary y →
    let Z := twoCalls μ half ρ n
      (left x) (left y) (imaginaryPart (right x)) (imaginaryPart (right y))
    recombine μ half ρinv n x y Z.1 Z.2 = alternating μ half (n + 1) x y

/-- Proposition `prop:correctness`, first assertion: the recursive
kernel computes the bilinear alternating product on imaginary inputs. -/
abbrev RecursiveAlternatingCorrect (μ : ℕ → R) (half : R) (ρ ρinv : ℕ → R) : Prop :=
  KernelParameters μ half ρ ρinv →
  ∀ (n : ℕ) (x y : Coordinates R n), IsImaginary x → IsImaginary y →
    recursiveAlternating μ half ρ ρinv n x y = alternating μ half n x y

/-- Proposition `prop:correctness`, full product reconstruction, over
the kernel's coefficient ring. The base-ring projection is additional
to this statement when the coefficient ring is a larger algebra. -/
abbrev RecursiveMultiplyCorrect (μ : ℕ → R) (half : R) (ρ ρinv : ℕ → R) : Prop :=
  KernelParameters μ half ρ ρinv →
  ∀ (n : ℕ) (x y : Coordinates R n),
    recursiveMultiply μ half ρ ρinv n x y = multiply μ n x y

end Statements
end MachineProofs.CayleyDickson
