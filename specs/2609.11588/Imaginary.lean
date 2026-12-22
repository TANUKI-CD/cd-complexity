module

public import specs.«2609.11588».Basic

/-!
# Scalar and imaginary parts

Source: `sources/2609.11588/main.tex`, Section 2, definitions of `Re`,
`Im`, and `Vₙ`, Definition `def:alternating-product`, Lemma
`lem:pure-product`, and Proposition `prop:scalar--imaginary`.

The parameter `half` is the inverse of `2`: statements requiring this
assume `half * 2 = 1`. This expresses the paper's hypothesis `2 ∈ Rˣ`
without introducing a choice of inverse into the coefficient-ring instance.
The final normalization statements also spell out the local trace and
commutator calculations discussed in Remark `rem:brown--hopkins`.
They use the explicitly defined scalar-involution trace `2 Re(x)`;
matching a separate literature presentation is a different claim.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson
universe u
variable {R : Type u} [CommRing R]

/-- Section 2: the scalar coordinate `Re(x)` is the coordinate of the
unit, namely the all-false bit word. -/
def realPart {n : ℕ} (x : Coordinates R n) : R := x (fun _ => false)

/-- Section 2: `Im(x) = x - Re(x)`, with the scalar embedded along the unit. -/
def imaginaryPart {n : ℕ} (x : Coordinates R n) : Coordinates R n :=
  x - scalar n (realPart x)

/-- Section 2: membership in `Vₙ`, the elements satisfying `conjugate x = -x`. -/
abbrev IsImaginary {n : ℕ} (x : Coordinates R n) : Prop := conjugate n x = -x

/-- Definition `def:alternating-product`, equation `eq:cross-def`:
`x ×ₙ y = (xy - yx)/2`. It is defined on all coordinates; the results in
the paper restrict its inputs to `Vₙ`. -/
def alternating (μ : ℕ → R) (half : R) (n : ℕ)
    (x y : Coordinates R n) : Coordinates R n :=
  half • (multiply μ n x y - multiply μ n y x)

namespace Statements

/-- Imaginary-part extraction is exactly masking the unit coordinate;
every nonunit coordinate is read unchanged. This is the sparse linear
preparation used for the recursive operands. -/
abbrev ImaginaryCoordinateFormula : Prop := ∀ (n : ℕ) (x : Coordinates R n) (i : Fin n → Bool),
  imaginaryPart x i = if i = (fun _ => false) then 0 else x i

/-- Section 2: `Re((a,b)) = Re(a)` in the concatenated basis. -/
abbrev RealPartPair : Prop := ∀ (n : ℕ) (a b : Coordinates R n),
  realPart (pair a b) = realPart a

/-- Section 2: taking the first half preserves the scalar coordinate. -/
abbrev RealPartLeft : Prop := ∀ (n : ℕ) (x : Coordinates R (n + 1)),
  realPart (left x) = realPart x

/-- Section 2: the scalar coordinate of a scalar element is that scalar. -/
abbrev RealPartScalar : Prop := ∀ (n : ℕ) (r : R), realPart (scalar n r) = r

/-- Section 2: reading the scalar coordinate is linear and preserves negation. -/
abbrev RealPartLinear : Prop := ∀ n : ℕ,
  (∀ x y : Coordinates R n, realPart (x + y) = realPart x + realPart y) ∧
  (∀ (r : R) (x : Coordinates R n), realPart (r • x) = r * realPart x) ∧
  (∀ x : Coordinates R n, realPart (-x) = -realPart x)

/-- Section 2, definition of `Re(x)`, without division by two. -/
abbrev TraceIdentity : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  x + conjugate n x = scalar n (2 * realPart x)

/-- Section 2: the involution fixes the scalar coordinate. -/
abbrev RealPartConjugate : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  realPart (conjugate n x) = realPart x

/-- Section 2: `Vₙ` is exactly the subspace with zero scalar coordinate,
under the paper's invertibility-of-two hypothesis. -/
abbrev ImaginaryIff (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (x : Coordinates R n), IsImaginary x ↔ realPart x = 0

/-- The local trace-zero assertion in Remark `rem:brown--hopkins`:
the scalar-involution trace is 2 Re(x), and its kernel is exactly Vₙ.
The inverse of two is an explicit source hypothesis. -/
abbrev ImaginaryTraceZero (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (x : Coordinates R n), IsImaginary x ↔ 2 * realPart x = 0

/-- Section 2: imaginary elements are closed under addition. -/
abbrev ImaginaryAdd : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  IsImaginary x → IsImaginary y → IsImaginary (x + y)

/-- Section 2: imaginary elements are closed under coefficient scalar action. -/
abbrev ImaginarySMul : Prop := ∀ (n : ℕ) (r : R) (x : Coordinates R n),
  IsImaginary x → IsImaginary (r • x)

/-- Section 2: the decomposition `x = Re(x) + Im(x)`. -/
abbrev ScalarImaginarySplit : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  x = scalar n (realPart x) + imaginaryPart x

/-- Section 2: `Im(x)` belongs to the imaginary subspace. -/
abbrev ImaginaryPartIsImaginary : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  IsImaginary (imaginaryPart x)

/-- Lemma `lem:involution`, last assertion: the square of an imaginary
element is the negative scalar norm. -/
abbrev ImaginarySquare (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (x : Coordinates R n), IsImaginary x →
    multiply μ n x x = -scalar n (quadratic μ n x)

/-- The symmetric-product identity used in the proof of Lemma
`lem:pure-product`, obtained by polarizing the imaginary-square identity. -/
abbrev ImaginaryAnticommutator (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (x y : Coordinates R n), IsImaginary x → IsImaginary y →
    multiply μ n x y + multiply μ n y x = -scalar n (2 * pairing μ n x y)

/-- Lemma `lem:pure-product`, equation `eq:pure-product`. -/
abbrev ImaginaryProduct (μ : ℕ → R) (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (x y : Coordinates R n), IsImaginary x → IsImaginary y →
    multiply μ n x y = -scalar n (pairing μ n x y) + alternating μ half n x y

/-- Lemma `lem:pure-product`: the alternating product of imaginary
elements is imaginary. -/
abbrev AlternatingIsImaginary (μ : ℕ → R) (half : R) : Prop :=
  ∀ (n : ℕ) (x y : Coordinates R n), IsImaginary x → IsImaginary y →
    IsImaginary (alternating μ half n x y)

/-- Lemma `lem:pure-product`: the alternating product is bilinear;
this stronger coordinate version also holds for inputs outside `Vₙ`. -/
abbrev AlternatingBilinear (μ : ℕ → R) (half : R) : Prop := ∀ n : ℕ,
  (∀ x y z : Coordinates R n,
    alternating μ half n (x + y) z = alternating μ half n x z + alternating μ half n y z) ∧
  (∀ x y z : Coordinates R n,
    alternating μ half n x (y + z) = alternating μ half n x y + alternating μ half n x z) ∧
  (∀ (r : R) (x y : Coordinates R n),
    alternating μ half n (r • x) y = r • alternating μ half n x y) ∧
  (∀ (r : R) (x y : Coordinates R n),
    alternating μ half n x (r • y) = r • alternating μ half n x y)

/-- Lemma `lem:pure-product`: the product is alternating and skew-symmetric. -/
abbrev AlternatingAlternating (μ : ℕ → R) (half : R) : Prop := ∀ n : ℕ,
  (∀ x : Coordinates R n, alternating μ half n x x = 0) ∧
  (∀ x y : Coordinates R n, alternating μ half n y x = -alternating μ half n x y)

/-- The local normalization in Remark `rem:brown--hopkins`:
the coordinate commutator is twice ×ₙ. This stronger identity holds
on all coordinates, without restricting the inputs to Vₙ. -/
abbrev AlternatingCommutatorNormalization (μ : ℕ → R) (half : R) : Prop :=
  half * 2 = 1 → ∀ (n : ℕ) (x y : Coordinates R n),
    (2 : R) • alternating μ half n x y = multiply μ n x y - multiply μ n y x

/-- For trace-zero inputs the scalar-involution trace of their
actual product is −2 times the source pairing. This states the
local constant in the trace-pairing comparison explicitly; it
does not identify an uninspected literature author's trace convention. -/
abbrev ImaginaryTracePairing (μ : ℕ → R) (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (x y : Coordinates R n), IsImaginary x → IsImaginary y →
    2 * realPart (multiply μ n x y) = (-2 : R) * pairing μ n x y

/-- Proposition `prop:scalar--imaginary`, equation `eq:scalar--imaginary`:
reconstruct full multiplication from the pairing, scalar-vector products,
and the alternating product on the imaginary subspace. -/
abbrev ScalarImaginaryProduct (μ : ℕ → R) (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (α β : R) (x y : Coordinates R n), IsImaginary x → IsImaginary y →
    multiply μ n (scalar n α + x) (scalar n β + y) =
      scalar n (α * β - pairing μ n x y) +
        α • y + β • x + alternating μ half n x y

end Statements
end MachineProofs.CayleyDickson
