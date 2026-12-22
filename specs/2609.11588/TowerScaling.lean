module

public import specs.«2609.11588».Imaginary
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Diagonal changes of Cayley–Dickson doubling parameters

Source: `sources/literature/FastCD2026/paper.pdf`, proof of
Corollary 4.3, the maps `D₀=id`,
`D_k(a,b)=(D_(k-1)a,τ_k D_(k-1)b)`, their product and
involution identities, and the transported octonion formula.

The coordinate result is stated for arbitrary commutative
coefficient rings and two parameter families. The required
identity is `ν_k τ_k²=μ_k`; the source takes `ν_k=-1` and
`τ_k²=-μ_k`. Inverse scalings are explicit. The equivalence
preserves the actual possibly nonassociative products.

The introduction and Remark `rem:brown--hopkins` in
`sources/2609.11588/main.tex` also discuss changing the standard
parameter −1 to +1 after extending scalars to ℂ. The concrete
specialization below proves this coordinate claim, including its
inverse, scalar coordinate, pairing and alternating product. It does
not assert an identification with an uninspected literature presentation.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u
variable {S : Type u} [CommRing S]

/-- The exact recursive source coordinate map `D_k`. The
coefficient at index zero is unused, as for doubling parameters. -/
def rescaleTower (τ : ℕ → S) : (n : ℕ) → Coordinates S n → Coordinates S n
  | 0, x => x
  | n + 1, x => pair (rescaleTower τ n (left x)) (τ (n + 1) • rescaleTower τ n (right x))

namespace Statements

/-- Each source coordinate change is linear over the common
coefficient ring; restriction to the original real field is
therefore also linear in the complexification. -/
abbrev RescaleTowerLinear : Prop := ∀ (τ : ℕ → S) (n : ℕ),
  (∀ x y : Coordinates S n, rescaleTower τ n (x + y) = rescaleTower τ n x + rescaleTower τ n y) ∧
  (∀ (r : S) (x : Coordinates S n), rescaleTower τ n (r • x) = r • rescaleTower τ n x)

/-- The displayed source computation `D_k(bar x)=bar(D_k x)`.
The doubling involution fixes coefficient scalars such as `τ_k`. -/
abbrev RescaleTowerConjugate : Prop := ∀ (τ : ℕ → S) (n : ℕ) (x : Coordinates S n),
  rescaleTower τ n (conjugate n x) = conjugate n (rescaleTower τ n x)

/-- The coordinate change fixes scalar multiples of the unit. -/
abbrev RescaleTowerScalar : Prop := ∀ (τ : ℕ → S) (n : ℕ) (r : S),
  rescaleTower τ n (scalar n r) = scalar n r

/-- The parameter change preserves the scalar coordinate and hence
the source scalar-involution trace 2 Re(x). -/
abbrev RescaleTowerRealPart : Prop := ∀ (τ : ℕ → S) (n : ℕ) (x : Coordinates S n),
  realPart (rescaleTower τ n x) = realPart x

/-- The coordinate change preserves the imaginary subspace,
as required by the source transported alternating formula. -/
abbrev RescaleTowerImaginary : Prop := ∀ (τ : ℕ → S) (n : ℕ) (x : Coordinates S n),
  IsImaginary x → IsImaginary (rescaleTower τ n x)

/-- The source product computation, for every level whose
parameters satisfy `ν_k τ_k²=μ_k`. It needs no associativity. -/
abbrev RescaleTowerMultiply : Prop := ∀ (τ μ ν : ℕ → S) (n : ℕ),
  (∀ k : ℕ, 1 ≤ k → k ≤ n → ν k * (τ k * τ k) = μ k) →
  ∀ x y : Coordinates S n,
    rescaleTower τ n (multiply μ n x y) = multiply ν n (rescaleTower τ n x) (rescaleTower τ n y)

/-- The same parameter relation preserves the actual weighted bilinear
pairing. This is a bilinear identity over the coefficient ring; its
complex specialization does not take complex conjugates of scalars. -/
abbrev RescaleTowerPairing : Prop := ∀ (τ μ ν : ℕ → S) (n : ℕ),
  (∀ k : ℕ, 1 ≤ k → k ≤ n → ν k * (τ k * τ k) = μ k) →
  ∀ x y : Coordinates S n,
    pairing ν n (rescaleTower τ n x) (rescaleTower τ n y) = pairing μ n x y

/-- Product preservation and linearity transport the actual
commutator-defined alternating product, with the same half. -/
abbrev RescaleTowerAlternating : Prop := ∀ (τ μ ν : ℕ → S) (half : S) (n : ℕ),
  (∀ k : ℕ, 1 ≤ k → k ≤ n → ν k * (τ k * τ k) = μ k) →
  ∀ x y : Coordinates S n,
    rescaleTower τ n (alternating μ half n x y) =
      alternating ν half n (rescaleTower τ n x) (rescaleTower τ n y)

/-- Composing the explicit inverse scalings recovers every
original coordinate. The source obtains these inverses from
nonzero `τ_k` in the coefficient field. -/
abbrev RescaleTowerInverse : Prop := ∀ (τ τinv : ℕ → S) (n : ℕ),
  (∀ k : ℕ, 1 ≤ k → k ≤ n → τ k * τinv k = 1) →
  ∀ x : Coordinates S n, rescaleTower τinv n (rescaleTower τ n x) = x

/-- The source parameter-changing algebra isomorphism as an
explicit linear equivalence, with its inverse, involution law
and actual multiplication preservation. -/
abbrev RescaleTowerEquivalence : Prop := ∀ (τ τinv μ ν : ℕ → S) (n : ℕ),
  (∀ k : ℕ, 1 ≤ k → k ≤ n → τ k * τinv k = 1) →
  (∀ k : ℕ, 1 ≤ k → k ≤ n → ν k * (τ k * τ k) = μ k) →
  ∃ e : Coordinates S n ≃ₗ[S] Coordinates S n,
    (∀ x, e x = rescaleTower τ n x) ∧ (∀ x, e.symm x = rescaleTower τinv n x) ∧
    (∀ x, e (conjugate n x) = conjugate n (e x)) ∧
    ∀ x y, e (multiply μ n x y) = multiply ν n (e x) (e y)

/-- The precise coordinate normalization mentioned in the main paper's
introduction: over ℂ the all−1 tower is isomorphic to the all+1 tower.
At each doubling multiply the second half by i; the inverse uses −i.
The source involution is ℂ-linear, so this is an algebra equivalence
preserving its conjugation and bilinear pairing, not a Hermitian claim.
No Brown–Hopkins theorem or presentation is assumed here. -/
abbrev ComplexSplitTowerEquivalence : Prop := ∀ n : ℕ,
  ∃ E : Coordinates ℂ n ≃ₗ[ℂ] Coordinates ℂ n,
    (∀ x, E x = rescaleTower (fun _ => Complex.I) n x) ∧
    (∀ x, E.symm x = rescaleTower (fun _ => -Complex.I) n x) ∧
    E (unitVector n) = unitVector n ∧
    (∀ x, realPart (E x) = realPart x) ∧
    (∀ x, E (conjugate n x) = conjugate n (E x)) ∧
    (∀ x y, E (multiply (fun _ => (-1 : ℂ)) n x y) =
      multiply (fun _ => (1 : ℂ)) n (E x) (E y)) ∧
    (∀ x y, pairing (fun _ => (1 : ℂ)) n (E x) (E y) =
      pairing (fun _ => (-1 : ℂ)) n x y) ∧
    ∀ x y, E (alternating (fun _ => (-1 : ℂ)) (1 / 2) n x y) =
      alternating (fun _ => (1 : ℂ)) (1 / 2) n (E x) (E y)

end Statements
end MachineProofs.CayleyDickson
