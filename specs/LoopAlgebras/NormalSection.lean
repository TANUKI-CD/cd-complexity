module

public import specs.LoopAlgebras.NormalAveraging

/-!
# Multiplication and centrality of normal-subloop averaging

Source: de Barros (1994), Proposition 3.1, the assertions that
the normalized sum of N is a central idempotent and that
R[L] splits into its two complementary factors.

The multiplication identities below are proved for the actual
finitely supported loop algebra, with arbitrary loop and quotient,
over any commutative coefficient ring. In particular, nuclear
associativity of the averaging element is part of the assertion;
ordinary commutation alone would not justify the splitting in a
possibly nonassociative loop algebra.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras.Statements

universe u v w
variable {R : Type w} [CommRing R]
variable {L : Type u} {Q : Type v} [MulOneClass L] [MulOneClass Q]

/-- Left multiplication by a formal basis element translates
an averaged coset, with arbitrary scalar coefficient. -/
abbrev NormalAverageBasisLeft : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q)
  (a : L) (t : Q) (r : R),
    MonoidAlgebra.single a r * normalAverage R c D t = r • normalAverage R c D (D.quotient a * t)

/-- Right multiplication translates the averaged coset in
the other order, without any associativity assumption. -/
abbrev NormalAverageBasisRight : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q)
  (a : L) (t : Q) (r : R),
    normalAverage R c D t * MonoidAlgebra.single a r = r • normalAverage R c D (t * D.quotient a)

/-- The averaged quotient section intertwines multiplication
by a single original loop basis element on the left. -/
abbrev NormalBasisSectionLeft : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q)
  (a : L) (r : R) (y : MonoidAlgebra R Q),
    MonoidAlgebra.single a r * normalQuotientSection R c D y =
      normalQuotientSection R c D (MonoidAlgebra.single (D.quotient a) r * y)

/-- The corresponding right multiplication by a basis element. -/
abbrev NormalBasisSectionRight : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q)
  (a : L) (r : R) (y : MonoidAlgebra R Q),
    normalQuotientSection R c D y * MonoidAlgebra.single a r =
      normalQuotientSection R c D (y * MonoidAlgebra.single (D.quotient a) r)

/-- The complete left multiplication identity, after linear
extension from formal basis elements in both factors. -/
abbrev NormalSectionLeft : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q)
  (x : MonoidAlgebra R L) (y : MonoidAlgebra R Q),
    x * normalQuotientSection R c D y =
      normalQuotientSection R c D (normalQuotientAlgebraMap R D x * y)

/-- The complete right multiplication identity. These two
identities imply that the quotient kernel annihilates the section. -/
abbrev NormalSectionRight : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q)
  (x : MonoidAlgebra R L) (y : MonoidAlgebra R Q),
    normalQuotientSection R c D y * x =
      normalQuotientSection R c D (y * normalQuotientAlgebraMap R D x)

/-- The averaging section preserves actual products when the
order of the normal subloop is invertible. -/
abbrev NormalSectionMultiply : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q),
  c * (D.kernel.card : R) = 1 → ∀ x y : MonoidAlgebra R Q,
    normalQuotientSection R c D (x * y) = normalQuotientSection R c D x * normalQuotientSection R c D y

/-- The quotient unit maps to the averaging element e. -/
abbrev NormalSectionOne : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q),
  normalQuotientSection R c D 1 = normalAveragingElement R c D

/-- Multiplication by e on either side is exactly averaging
the quotient of the original element. -/
abbrev NormalAveragingElementProjection : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q)
  (x : MonoidAlgebra R L),
    x * normalAveragingElement R c D = normalQuotientSection R c D (normalQuotientAlgebraMap R D x) ∧
    normalAveragingElement R c D * x = normalQuotientSection R c D (normalQuotientAlgebraMap R D x)

/-- De Barros's central idempotent assertion in full: e²=e,
e commutes with every element, and e lies in all three nuclei.
These are the identities required for a direct-product splitting
of the nonassociative loop algebra. -/
abbrev NormalAveragingCentralIdempotent : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q),
  c * (D.kernel.card : R) = 1 →
    let e := normalAveragingElement R c D
    e * e = e ∧ (∀ x : MonoidAlgebra R L, e * x = x * e) ∧
      (∀ x y : MonoidAlgebra R L, (e * x) * y = e * (x * y)) ∧
      (∀ x y : MonoidAlgebra R L, (x * e) * y = x * (e * y)) ∧
      (∀ x y : MonoidAlgebra R L, (x * y) * e = x * (y * e))

end MachineProofs.LoopAlgebras.Statements
