module

public import specs.LoopAlgebras.NormalSection

/-!
# De Barros's general normal-subloop decomposition

Source: de Barros, *Loop Rings of I.P. Loops* (1994),
Proposition 3.1, used in `sources/quasilinear-loop-algebras/main.tex`,
proof of Theorem `thm:decomposition`.

For an arbitrary loop L, finite normal subloop N, and commutative
ring R in which |N| is invertible, the source asserts
R[L] ≅ R[L/N] ⊕ Δ_R(L:N). The quotient is represented by its
natural epimorphism in `FiniteNormalQuotient`. The final statement
gives an explicit R-linear bijection, its inverse, and preservation
of both actual component products. This expresses the algebra
isomorphism without assuming associativity of either loop algebra.

The complementary factors are also identified literally as R[L]e
and R[L](1-e), where e is the source's averaging idempotent.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras.Statements

universe u v w
variable {R : Type w} [CommRing R]
variable {L : Type u} {Q : Type v} [MulOneClass L] [MulOneClass Q]

/-- The explicit complementary projection is x-s(q(x)). -/
abbrev NormalKernelProjectionApply : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q)
  (x : MonoidAlgebra R L),
    normalKernelProjection R c D x = x - normalQuotientSection R c D (normalQuotientAlgebraMap R D x)

/-- The complementary projection lands in the actual quotient
kernel, not merely in an abstract isomorphic factor. -/
abbrev NormalKernelProjectionMembership : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q),
  c * (D.kernel.card : R) = 1 → ∀ x : MonoidAlgebra R L,
    normalKernelProjection R c D x ∈ normalQuotientKernel R D

/-- The source's formula for the complementary projection
as right multiplication by 1-e. -/
abbrev NormalKernelProjectionComplement : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q)
  (x : MonoidAlgebra R L),
    normalKernelProjection R c D x = x * (1 - normalAveragingElement R c D)

/-- Multiplicativity of the second component of the source
direct-product decomposition, including all cross-term cancellations. -/
abbrev NormalKernelProjectionMultiply : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q),
  c * (D.kernel.card : R) = 1 → ∀ x y : MonoidAlgebra R L,
    normalKernelProjection R c D (x * y) = normalKernelProjection R c D x * normalKernelProjection R c D y

/-- The complementary projection fixes every element of Δ_R(L:N). -/
abbrev NormalKernelProjectionFixesKernel : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q)
  (x : MonoidAlgebra R L), x ∈ normalQuotientKernel R D → normalKernelProjection R c D x = x

/-- The complementary projection vanishes on the averaged quotient. -/
abbrev NormalKernelProjectionKillsSection : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q),
  c * (D.kernel.card : R) = 1 → ∀ x : MonoidAlgebra R Q,
    normalKernelProjection R c D (normalQuotientSection R c D x) = 0

/-- The first complementary factor is literally R[L]e,
identified with the image of the averaged quotient section. -/
abbrev NormalAveragingPrincipalFactor : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q),
  c * (D.kernel.card : R) = 1 →
    Set.range (normalQuotientSection R c D) =
      Set.range (fun x : MonoidAlgebra R L => x * normalAveragingElement R c D)

/-- The second complementary factor is literally R[L](1-e),
and equals the source's Δ_R(L:N). -/
abbrev NormalKernelPrincipalFactor : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q),
  c * (D.kernel.card : R) = 1 →
    (normalQuotientKernel R D : Set (MonoidAlgebra R L)) =
      Set.range (fun x : MonoidAlgebra R L => x * (1 - normalAveragingElement R c D))

/-- Proposition 3.1 in full generality, in its natural quotient-map
form. The R-linear bijection is x ↦ (q(x),x(1-e)), with explicit
inverse (a,b) ↦ s(a)+b, and preserves the original loop-algebra
products in both components. L and L/N may be infinite and
nonassociative; no centrality assumption on N is made. -/
abbrev GeneralNormalQuotientDecomposition : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q),
  c * (D.kernel.card : R) = 1 →
    ∃ E : MonoidAlgebra R L ≃ₗ[R] (MonoidAlgebra R Q × normalQuotientKernel R D),
      (∀ x, (E x).1 = normalQuotientAlgebraMap R D x ∧ (E x).2.val = normalKernelProjection R c D x) ∧
      (∀ z, E.symm z = normalQuotientSection R c D z.1 + z.2.val) ∧
      (∀ x y, (E (x * y)).1 = (E x).1 * (E y).1 ∧
        (E (x * y)).2.val = (E x).2.val * (E y).2.val)

/-- The literal hypothesis and conclusion of Proposition 3.1:
if |N| is a unit in R, then R[L] is isomorphic to
R[L/N] ⊕ Δ_R(L:N), with the first component the natural
quotient map and with componentwise multiplication. The
preceding statement additionally supplies its explicit inverse. -/
abbrev DeBarrosProposition31 : Prop := ∀ D : FiniteNormalQuotient L Q,
  IsUnit (D.kernel.card : R) →
    ∃ E : MonoidAlgebra R L ≃ₗ[R] (MonoidAlgebra R Q × normalQuotientKernel R D),
      (∀ x, (E x).1 = normalQuotientAlgebraMap R D x) ∧
      (∀ x y, (E (x * y)).1 = (E x).1 * (E y).1 ∧
        (E (x * y)).2.val = (E x).2.val * (E y).2.val)

end MachineProofs.LoopAlgebras.Statements
