module

public import specs.Arithmetic.Bilinear
public import Mathlib.Algebra.Algebra.RestrictScalars

/-!
# Collecting and transporting bilinear decompositions

Source: `sources/2609.11588/main.tex`, proof of Corollary
`thm:rank`, the collection of separate linear-form products and
composition with fixed linear coordinate changes; and
`sources/literature/FastCD2026/paper.pdf`, Corollary 4.3.
Restriction of scalars replaces each coefficient-algebra product
by its actual base-ring bilinear formula. The product of the two
numbers of terms is proved from the formulas, without assuming a
unit-cost coefficient-algebra multiplication.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe u v w t u' v' w' s
variable {R : Type u} [CommRing R]

/-- Collecting products indexed by any finite source family
gives a literal rank bound with its cardinality. -/
abbrev FiniteIndexedBilinearRank {U : Type v} {V : Type w} {W : Type t}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W] : Prop :=
  ∀ (κ : Type s) [Fintype κ] (f : U → V → W)
    (L : κ → U →ₗ[R] R) (M : κ → V →ₗ[R] R) (weight : κ → W),
    (∀ x y, f x y = ∑ j, (L j x * M j y) • weight j) →
      HasBilinearRankAtMost (R := R) f (Fintype.card κ)

/-- Fixed linear changes of either input and the output preserve
the number of separate products, as in the source rank arguments. -/
abbrev BilinearRankLinearComposition {U : Type v} {V : Type w} {W : Type t}
    {U' : Type u'} {V' : Type v'} {W' : Type w'}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module R U] [Module R V] [Module R W]
    [Module R U'] [Module R V'] [Module R W'] : Prop :=
  ∀ (f : U → V → W) (r : ℕ), HasBilinearRankAtMost (R := R) f r →
    ∀ (L : U' →ₗ[R] U) (M : V' →ₗ[R] V) (C : W →ₗ[R] W'),
      HasBilinearRankAtMost (R := R) (fun x y => C (f (L x) (M y))) r

/-- Separate bilinear product lists can be concatenated, as in
adding the source nonrecursive and recursive contributions. -/
abbrev BilinearRankAddition {U : Type v} {V : Type w} {W : Type t}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W] : Prop :=
  ∀ (f g : U → V → W) (r s : ℕ),
    HasBilinearRankAtMost (R := R) f r → HasBilinearRankAtMost (R := R) g s →
      HasBilinearRankAtMost (R := R) (fun x y => f x y + g x y) (r + s)

/-- Replacing each of `r` coefficient-algebra products by a
base-ring formula with `β` terms gives `r*β` separate base-ring
products. This includes the technical note's three-real-product
implementation of each complex product. -/
abbrev BilinearRankRestrictScalars {S : Type s} [CommRing S] [Algebra R S]
    {U : Type v} {V : Type w} {W : Type t}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module S U] [Module S V] [Module S W]
    [Module R U] [Module R V] [Module R W]
    [IsScalarTower R S U] [IsScalarTower R S V] [IsScalarTower R S W] : Prop :=
  ∀ (f : U → V → W) (r β : ℕ), HasBilinearRankAtMost (R := S) f r →
    HasBilinearRankAtMost (R := R) (fun a b : S => a * b) β →
      HasBilinearRankAtMost (R := R) f (r * β)

end MachineProofs.Arithmetic.Statements
