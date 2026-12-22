module

public import specs.«2609.11588».Imaginary

/-!
# The doubled alternating product and the two-call identity

Source: `sources/2609.11588/main.tex`, Section 3, equation
`eq:imaginary-splitting`, equation `eq:cross-expanded` in the proof
of Proposition `prop:doubled-alt`, and Theorem
`thm:two-call`. The coefficient ring here can be either the paper's `R`
or its commutative coefficient algebra `S`. Its involution fixes those
coefficients, as specified in `Basic.lean`.

The paper's level is `n+1` below. The formulas are valid at every doubled
level; the recursive algorithm uses the two-call identity at levels ≥ 3.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson
universe u
variable {R : Type u} [CommRing R]

/-- Equation `eq:DH`, first line: `D = u×v + μₙ s×t`, with the paper's
level equal to `n+1`. -/
def diagonal (μ : ℕ → R) (half : R) (n : ℕ)
    (u v s t : Coordinates R n) : Coordinates R n :=
  alternating μ half n u v + μ (n + 1) • alternating μ half n s t

/-- Equation `eq:DH`, second line: `H = u×t + s×v`. -/
def mixed (μ : ℕ → R) (half : R) (n : ℕ)
    (u v s t : Coordinates R n) : Coordinates R n :=
  alternating μ half n u t + alternating μ half n s v

/-- Equation `eq:zpm`: the two half-size calls. The minus input is
written using the scalar `-ρ`, which is exactly subtraction of `ρ s`. -/
def twoCalls (μ : ℕ → R) (half ρ : R) (n : ℕ)
    (u v s t : Coordinates R n) : Coordinates R n × Coordinates R n :=
  (alternating μ half n (u + ρ • s) (v + ρ • t),
   alternating μ half n (u + (-ρ) • s) (v + (-ρ) • t))

namespace Statements

/-- Equation `eq:imaginary-splitting`: `(u, γ+s)` is imaginary when
`u` is imaginary; its second component is unrestricted. -/
abbrev ImaginaryPair : Prop := ∀ (n : ℕ) (u b : Coordinates R n),
  IsImaginary (pair u b) ↔ IsImaginary u

/-- Equation `eq:imaginary-splitting`: the first half of an imaginary
element is imaginary. -/
abbrev ImaginaryLeft : Prop := ∀ (n : ℕ) (x : Coordinates R (n + 1)),
  IsImaginary x → IsImaginary (left x)

/-- Section 2, `V₀` has rank zero: its only element is zero when two
is invertible. This is also used to verify the level-one base case. -/
abbrev ImaginaryZeroDim (half : R) : Prop := half * 2 = 1 →
  ∀ x : Coordinates R 0, IsImaginary x → x = 0

/-- Scalar base case: the alternating product at level zero vanishes. -/
abbrev AlternatingZero (μ : ℕ → R) (half : R) : Prop :=
  ∀ x y : Coordinates R 0, alternating μ half 0 x y = 0

/-- Section 3, immediately after `thm:two-call`: `C₁` vanishes on the
rank-one imaginary subspace. -/
abbrev AlternatingOne (μ : ℕ → R) (half : R) : Prop := half * 2 = 1 →
  ∀ x y : Coordinates R 1, IsImaginary x → IsImaginary y →
    alternating μ half 1 x y = 0

/-- Equation `eq:cross-expanded`: expand the alternating product of
two doubled imaginary elements before splitting their second halves
into scalar and imaginary parts. The lower vectors `u,v` are imaginary;
the second halves `b,d` are unrestricted. The paper's level is `n+1`. -/
abbrev AlternatingPairExpanded (μ : ℕ → R) (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (u v b d : Coordinates R n), IsImaginary u → IsImaginary v →
    alternating μ half (n + 1) (pair u b) (pair v d) =
      pair
        (half • (multiply μ n u v - multiply μ n v u +
          μ (n + 1) • (multiply μ n (conjugate n d) b - multiply μ n (conjugate n b) d)))
        (multiply μ n d u - multiply μ n b v)

/-- Proposition `prop:doubled-alt`, equation `eq:doubled-alt`, with all
four lower-level vectors explicitly required to be imaginary. -/
abbrev DoubledAlternating (μ : ℕ → R) (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (u v s t : Coordinates R n) (γ δ : R),
    IsImaginary u → IsImaginary v → IsImaginary s → IsImaginary t →
    alternating μ half (n + 1) (pair u (scalar n γ + s)) (pair v (scalar n δ + t)) =
      pair
        (diagonal μ half n u v s t + μ (n + 1) • (δ • s - γ • t))
        (scalar n (pairing μ n s v - pairing μ n t u) + δ • u - γ • v -
          mixed μ half n u v s t)

/-- The bilinear expansion in the proof of Theorem `thm:two-call`:
`Z₊ = D+ρH`, `Z₋ = D-ρH`. Unlike the doubled-product identity, this
expansion holds for all lower-level coordinates. -/
abbrev TwoCallExpansion (μ : ℕ → R) (half : R) : Prop :=
  ∀ (n : ℕ) (ρ : R) (u v s t : Coordinates R n), ρ * ρ = μ (n + 1) →
    (twoCalls μ half ρ n u v s t).1 =
      diagonal μ half n u v s t + ρ • mixed μ half n u v s t ∧
    (twoCalls μ half ρ n u v s t).2 =
      diagonal μ half n u v s t - ρ • mixed μ half n u v s t

/-- Theorem `thm:two-call`, equation `eq:two-call-formula`.
`ρinv` is the inverse of `ρ`; thus `half * ρinv` is `1/(2ρ)`.
The hypotheses display both inverses and the required square-root identity. -/
abbrev TwoCallFormula (μ : ℕ → R) (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (ρ ρinv : R) (u v s t : Coordinates R n) (γ δ : R),
    ρ * ρ = μ (n + 1) → ρ * ρinv = 1 →
    IsImaginary u → IsImaginary v → IsImaginary s → IsImaginary t →
    let Z := twoCalls μ half ρ n u v s t
    alternating μ half (n + 1) (pair u (scalar n γ + s)) (pair v (scalar n δ + t)) =
      pair
        (half • (Z.1 + Z.2) + μ (n + 1) • (δ • s - γ • t))
        (scalar n (pairing μ n s v - pairing μ n t u) + δ • u - γ • v -
          (half * ρinv) • (Z.1 - Z.2))

end Statements
end MachineProofs.CayleyDickson
