module

public import specs.«2609.11588».ComplexKernelRank
public import specs.«2609.11588».SharpBilinearMaps

/-!
# Fixed coordinate maps in the sign-dependent real rank argument

Source: `sources/literature/FastCD2026/paper.pdf`, equations
(1.5)–(1.6), Corollary 2.1, and proof of Corollary 4.3.
The source splitting is `X=(u,γ+s)`. All input transformations
are fixed linear maps on one original operand. The displayed
output maps are the fixed linear recombinations of actual lower
alternating-product values used in the rank argument.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u
variable {R : Type u} [CommRing R]

/-- Select the nonunit coordinates of the source first half `u`. -/
def rankUpperPart (layout : PackedTowerLayout) (n : ℕ) :
    (NonunitIndex (n + 1) → R) →ₗ[R] (NonunitIndex n → R) :=
  LinearMap.pi (fun i => (LinearMap.proj (.inl i)).comp (splitNonunit layout n))

/-- Select the nonunit coordinates of the source second-half
imaginary part `s`, omitting its separate scalar `γ`. -/
def rankLowerPart (layout : PackedTowerLayout) (n : ℕ) :
    (NonunitIndex (n + 1) → R) →ₗ[R] (NonunitIndex n → R) :=
  LinearMap.pi (fun i => (LinearMap.proj (.inr (.inr i))).comp (splitNonunit layout n))

/-- The fixed real two-call input `u+ρs`, allowing either sign of `ρ`. -/
def rankRealChild (layout : PackedTowerLayout) (n : ℕ) (ρ : R) :
    (NonunitIndex (n + 1) → R) →ₗ[R] (NonunitIndex n → R) :=
  rankUpperPart layout n + ρ • rankLowerPart layout n

/-- The fixed complex one-call input, formed separately from
each original real operand and its source split coordinates. -/
noncomputable def rankComplexChild (layout : PackedTowerLayout) (n : ℕ) (ρ : ℂ) :
    (NonunitIndex (n + 1) → ℝ) →ₗ[ℝ] (NonunitIndex n → ℂ) :=
  LinearMap.pi (fun i =>
    Complex.ofRealAm.toLinearMap.comp ((LinearMap.proj i).comp (rankUpperPart layout n)) +
      ρ • Complex.ofRealAm.toLinearMap.comp ((LinearMap.proj i).comp (rankLowerPart layout n)))

/-- Embed a lower real vector into both parent halves with
fixed coefficients. In two-call recombination these are
`a=1/2` and `b=±(2ρ)⁻¹`. -/
def rankRealOutput (n : ℕ) (a b : R) : Coordinates R n →ₗ[R] Coordinates R (n + 1) :=
  LinearMap.pi (fun i => (if i 0 then b else a) • LinearMap.proj (Fin.tail i))

/-- One complex result contributes recovered diagonal and
negative recovered mixed vectors to the two real parent halves. -/
noncomputable def rankComplexOutput (n : ℕ) (π₀ π₁ : ℂ →ₗ[ℝ] ℝ) :
    Coordinates ℂ n →ₗ[ℝ] Coordinates ℝ (n + 1) :=
  LinearMap.pi (fun i => if i 0 then -(π₁.comp (LinearMap.proj (Fin.tail i)))
    else π₀.comp (LinearMap.proj (Fin.tail i)))

namespace Statements

/-- The exact source layout's two vector selectors decode to
`u` and `s`, including their known zero lower-unit coefficients. -/
abbrev RankSplitHalves : Prop := ∀ (layout : PackedTowerLayout) (n : ℕ) (x : NonunitIndex (n + 1) → R),
  insertNonunit n (rankUpperPart layout n x) = left (insertNonunit (n + 1) x) ∧
  insertNonunit n (rankLowerPart layout n x) = imaginaryPart (right (insertNonunit (n + 1) x))

/-- The fixed real child inputs are literally the source `u+ρs`. -/
abbrev RankRealChildDecode : Prop := ∀ (layout : PackedTowerLayout) (n : ℕ) (ρ : R)
  (x : NonunitIndex (n + 1) → R), insertNonunit n (rankRealChild layout n ρ x) =
    left (insertNonunit (n + 1) x) + ρ • imaginaryPart (right (insertNonunit (n + 1) x))

/-- The fixed complex child inputs are the included source
real vectors with the stated complex-root coefficient. -/
abbrev RankComplexChildDecode : Prop := ∀ (layout : PackedTowerLayout) (n : ℕ) (ρ : ℂ)
  (x : NonunitIndex (n + 1) → ℝ), insertNonunit n (rankComplexChild layout n ρ x) =
    mapCoefficients (algebraMap ℝ ℂ) n (left (insertNonunit (n + 1) x)) +
      ρ • mapCoefficients (algebraMap ℝ ℂ) n (imaginaryPart (right (insertNonunit (n + 1) x)))

/-- The fixed real output map is exactly the two displayed
parent half-vectors with their source coefficients. -/
abbrev RankRealOutputDecode : Prop := ∀ (n : ℕ) (a b : R) (z : Coordinates R n),
  rankRealOutput n a b z = pair (a • z) (b • z)

/-- The one-call output map is exactly its two source recovery vectors. -/
abbrev RankComplexOutputDecode : Prop := ∀ (n : ℕ) (π₀ π₁ : ℂ →ₗ[ℝ] ℝ) (z : Coordinates ℂ n),
  rankComplexOutput n π₀ π₁ z = pair (projectCoefficients π₀ n z) (-projectCoefficients π₁ n z)

/-- The two-call sum/difference output is the sum of two
fixed output maps applied separately to the two child values. -/
abbrev RankTwoCallOutputSum : Prop := ∀ (n : ℕ) (a c : R) (zPlus zMinus : Coordinates R n),
  pair (a • (zPlus + zMinus)) ((-c) • (zPlus - zMinus)) =
    rankRealOutput n a (-c) zPlus + rankRealOutput n a c zMinus

/-- The source nonrecursive map on full imaginary operands
contributes at most `6(2^n-1)` real/base-ring bilinear products.
The fixed source packing and unpacking introduce no new terms. -/
abbrev NonrecursiveImaginaryRank : Prop := ∀ (μ : ℕ → R) (n : ℕ), 1 ≤ n →
  HasBilinearRankAtMost (R := R) (fun x y : NonunitIndex (n + 1) → R =>
    nonrecursive μ n (insertNonunit (n + 1) x) (insertNonunit (n + 1) y)) (6 * (2 ^ n - 1))

end Statements
end MachineProofs.CayleyDickson
