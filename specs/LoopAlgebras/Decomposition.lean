module

public import specs.LoopAlgebras.Basic
public import specs.«2609.11588».Coefficients

/-!
# Coordinate verification of the loop algebra decomposition

Source: `sources/quasilinear-loop-algebras/main.tex`, equation
`eq:signed-xor`, Definition `def:CD-loop`, and Theorem
`thm:decomposition`. These intermediate statements connect the integer
signed-basis rule to multiplication over an arbitrary coefficient ring.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras
universe u
variable (R : Type u) [CommRing R]

/-- The image of `σ_n(p,q) ∈ {+1,-1}` in the coefficient ring. -/
def signCoefficient (b : Bool) : R := if b then -1 else 1

/-- Section 2: extend the integer standard basis `e_p` to the
coefficient ring using its canonical integer homomorphism. -/
def coefficientBasis (n : ℕ) (p : Index n) : CayleyDickson.Coordinates R n :=
  CayleyDickson.mapCoefficients (Int.castRingHom R) n (integerBasis n p)

variable {R}

/-- Equation `eq:signed-xor` extended bilinearly: the standard
Cayley–Dickson product as a signed convolution on the index group. -/
def twistedProduct (n : ℕ) (x y : CayleyDickson.Coordinates R n) :
    CayleyDickson.Coordinates R n :=
  fun k => ∑ p : Index n, ∑ q : Index n,
    if xorIndex p q = k then (x p * y q) * signCoefficient R (twist n p q) else 0

namespace Statements

/-- Standard basis coordinates after changing the coefficient ring. -/
abbrev CoefficientBasisApply : Prop := ∀ (n : ℕ) (p i : Index n),
  coefficientBasis R n p i = if i = p then 1 else 0

/-- Every coordinate vector has its standard-basis expansion. -/
abbrev BasisExpansion : Prop := ∀ (n : ℕ) (x : CayleyDickson.Coordinates R n),
  (∑ p : Index n, x p • coefficientBasis R n p) = x

/-- Equation `eq:signed-xor` over `R`, transported from the integer rule. -/
abbrev CoefficientBasisProduct : Prop := ∀ (n : ℕ) (p q : Index n),
  CayleyDickson.multiply (fun _ => (-1 : R)) n
    (coefficientBasis R n p) (coefficientBasis R n q) =
    signCoefficient R (twist n p q) • coefficientBasis R n (xorIndex p q)

/-- Internal finite-sum form of bilinearity in the first operand,
used to extend the basis multiplication rule to arbitrary elements. -/
abbrev MultiplySumLeft (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (f : Index n → CayleyDickson.Coordinates R n) (y : CayleyDickson.Coordinates R n),
    CayleyDickson.multiply μ n (∑ p : Index n, f p) y =
      ∑ p : Index n, CayleyDickson.multiply μ n (f p) y

/-- Internal finite-sum form of bilinearity in the second operand. -/
abbrev MultiplySumRight (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (x : CayleyDickson.Coordinates R n) (f : Index n → CayleyDickson.Coordinates R n),
    CayleyDickson.multiply μ n x (∑ p : Index n, f p) =
      ∑ p : Index n, CayleyDickson.multiply μ n x (f p)

/-- Equation `eq:signed-xor` extended bilinearly to full products. -/
abbrev StandardProductConvolution : Prop := ∀ (n : ℕ) (x y : CayleyDickson.Coordinates R n),
  CayleyDickson.multiply (fun _ => (-1 : R)) n x y = twistedProduct n x y

/-- Definition `def:CD-loop` in positive/negative coordinates. An
untwisted pair contributes equal signs to `[e_k]`; a negatively twisted
pair contributes opposite signs, and vice versa for `[-e_k]`. -/
abbrev LoopProductCoordinates : Prop := ∀ (n : ℕ) (x y : LoopCoordinates R n),
  (∀ k : Index n, loopProduct n x y (false, k) =
    ∑ p : Index n, ∑ q : Index n, if xorIndex p q = k then
      (if twist n p q then x (false, p) * y (true, q) + x (true, p) * y (false, q)
       else x (false, p) * y (false, q) + x (true, p) * y (true, q)) else 0) ∧
  (∀ k : Index n, loopProduct n x y (true, k) =
    ∑ p : Index n, ∑ q : Index n, if xorIndex p q = k then
      (if twist n p q then x (false, p) * y (false, q) + x (true, p) * y (true, q)
       else x (false, p) * y (true, q) + x (true, p) * y (false, q)) else 0)

end Statements
end MachineProofs.LoopAlgebras
