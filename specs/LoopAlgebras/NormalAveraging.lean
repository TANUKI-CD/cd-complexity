module

public import specs.LoopAlgebras.NormalQuotient
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Averaging over a finite normal subloop

Source: de Barros (1994), Section 2's quotient-kernel and
generator description (printed pp. 2–3, PDF pp. 3–4), and
Proposition 3.1 and its proof (printed p. 6, PDF p. 7).
The coefficient ring R is arbitrary and commutative. The loop
algebra is Mathlib's actual finitely supported convolution algebra
`MonoidAlgebra R L`, which permits nonassociative multiplication
and does not require L to be finite.

Write m=|N| and let c*m=1. The source's central idempotent is
`c * Σ_(n∈N) [n]`. More generally, averaging a quotient basis
element [t] means `c * Σ_(q(a)=t) [a]`. The section defined below
extends this assignment linearly. Its multiplication properties
and its splitting of the actual quotient map are proved separately.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

universe u v w
variable (R : Type w) [CommRing R]
variable {L : Type u} {Q : Type v} [MulOneClass L] [MulOneClass Q]

/-- The literal sum of the formal loop elements in a quotient
coset. It has finite support even for an infinite loop. -/
noncomputable def normalFiberSum (D : FiniteNormalQuotient L Q) (t : Q) : MonoidAlgebra R L :=
  ∑ a ∈ normalQuotientFiber D t, MonoidAlgebra.single a (1 : R)

/-- The averaged coset, with c the supplied inverse of |N|. -/
noncomputable def normalAverage (c : R) (D : FiniteNormalQuotient L Q) (t : Q) : MonoidAlgebra R L :=
  c • normalFiberSum R D t

/-- The source quotient epimorphism R[L] → R[L/N], extending
the natural quotient map on actual formal basis elements. -/
noncomputable def normalQuotientAlgebraMap (D : FiniteNormalQuotient L Q) :
    MonoidAlgebra R L →ₗ[R] MonoidAlgebra R Q :=
  MonoidAlgebra.mapDomainLinearMap R R D.quotient

/-- The linear extension of the averaged quotient basis. Its
being a multiplicative section is a theorem, not a defining field. -/
noncomputable def normalQuotientSection (c : R) (D : FiniteNormalQuotient L Q) :
    MonoidAlgebra R Q →ₗ[R] MonoidAlgebra R L :=
  (Finsupp.linearCombination R (normalAverage R c D)).comp
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The source ideal Δ_R(L:N), defined as the actual quotient
map's kernel; two-sided multiplication closure is proved below. -/
noncomputable def normalQuotientKernel (D : FiniteNormalQuotient L Q) :
    Submodule R (MonoidAlgebra R L) := (normalQuotientAlgebraMap R D).ker

/-- The source's projection x ↦ x(1-e), expressed linearly as
x minus its averaged quotient. Its product formula is proved below. -/
noncomputable def normalKernelProjection (c : R) (D : FiniteNormalQuotient L Q) :
    MonoidAlgebra R L →ₗ[R] MonoidAlgebra R L :=
  LinearMap.id - (normalQuotientSection R c D).comp (normalQuotientAlgebraMap R D)

/-- The averaging element e=|N|⁻¹Σ_(n∈N)[n] in the proof of
Proposition 3.1. Equality with that literal sum is stated below. -/
noncomputable def normalAveragingElement (c : R) (D : FiniteNormalQuotient L Q) : MonoidAlgebra R L :=
  normalAverage R c D 1

variable {R}

namespace Statements

/-- Section 2: the kernel of a loop-algebra quotient is a
two-sided ideal for the actual nonassociative products. This
holds for every loop homomorphism, without a finite-kernel or
inverse-cardinality hypothesis. -/
abbrev LoopQuotientKernelIdeal : Prop := ∀ (q : L →* Q) (x y : MonoidAlgebra R L),
  x ∈ (MonoidAlgebra.mapDomainLinearMap R R q).ker →
    x * y ∈ (MonoidAlgebra.mapDomainLinearMap R R q).ker ∧
    y * x ∈ (MonoidAlgebra.mapDomainLinearMap R R q).ker

/-- Section 2: the quotient kernel is exactly the coefficient
span of the products `[a](1-[n])` with `q(n)=1`. Thus it has
the source's ideal generators `1-n`. The quotient is a loop,
the natural map is onto, and both loop division laws are
explicit. The kernel may be infinite; no order is inverted. -/
abbrev LoopQuotientKernelGenerated : Prop := ∀ q : L →* Q,
  HasLoopDivision L → HasLoopDivision Q → Function.Surjective q →
  (MonoidAlgebra.mapDomainLinearMap R R q).ker =
    Submodule.span R {z : MonoidAlgebra R L | ∃ a n : L, q n = 1 ∧
      z = MonoidAlgebra.single a (1 : R) * (1 - MonoidAlgebra.single n (1 : R))}

/-- The same literal generator description for the finite
normal-subloop data used in Proposition 3.1. It holds even
when the normal-subloop order is not invertible in R. -/
abbrev NormalQuotientKernelGenerated : Prop := ∀ D : FiniteNormalQuotient L Q,
  normalQuotientKernel R D =
    Submodule.span R {z : MonoidAlgebra R L | ∃ a n : L, n ∈ D.kernel ∧
      z = MonoidAlgebra.single a (1 : R) * (1 - MonoidAlgebra.single n (1 : R))}

/-- The fiber of the identity is N, so this is the literal
averaging element displayed by de Barros. -/
abbrev NormalAveragingElementFormula : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q),
  normalAveragingElement R c D = c • ∑ n ∈ D.kernel, MonoidAlgebra.single n (1 : R)

/-- Left multiplication by a formal loop basis element
translates the whole coset sum, by normality and loop division. -/
abbrev NormalFiberSumLeft : Prop := ∀ (D : FiniteNormalQuotient L Q) (a : L) (t : Q),
  MonoidAlgebra.single a (1 : R) * normalFiberSum R D t =
    normalFiberSum R D (D.quotient a * t)

/-- The corresponding right multiplication of coset sums. -/
abbrev NormalFiberSumRight : Prop := ∀ (D : FiniteNormalQuotient L Q) (a : L) (t : Q),
  normalFiberSum R D t * MonoidAlgebra.single a (1 : R) =
    normalFiberSum R D (t * D.quotient a)

/-- Evaluation of the actual quotient map on every formal
basis element, including arbitrary coefficients in R. -/
abbrev NormalQuotientAlgebraMapSingle : Prop := ∀ (D : FiniteNormalQuotient L Q) (a : L) (r : R),
  normalQuotientAlgebraMap R D (MonoidAlgebra.single a r) = MonoidAlgebra.single (D.quotient a) r

/-- The quotient map preserves the possibly nonassociative
convolution products, not just their values on a selected basis. -/
abbrev NormalQuotientAlgebraMapMultiply : Prop := ∀ (D : FiniteNormalQuotient L Q)
  (x y : MonoidAlgebra R L),
    normalQuotientAlgebraMap R D (x * y) = normalQuotientAlgebraMap R D x * normalQuotientAlgebraMap R D y

/-- The image of an averaged coset, with the cardinality
factor explicit before assuming its inverse exists. -/
abbrev NormalAverageQuotient : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q) (t : Q),
  normalQuotientAlgebraMap R D (normalAverage R c D t) =
    (c * (D.kernel.card : R)) • MonoidAlgebra.single t (1 : R)

/-- The section's precise action on formal quotient basis elements. -/
abbrev NormalQuotientSectionSingle : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q) (t : Q) (r : R),
  normalQuotientSection R c D (MonoidAlgebra.single t r) = r • normalAverage R c D t

/-- When |N| is invertible, averaging is a section of the
actual quotient epimorphism on every finitely supported input. -/
abbrev NormalQuotientSectionRightInverse : Prop := ∀ (c : R) (D : FiniteNormalQuotient L Q),
  c * (D.kernel.card : R) = 1 →
    Function.RightInverse (normalQuotientSection R c D) (normalQuotientAlgebraMap R D)

/-- Δ_R(L:N) is a two-sided ideal for the original loop
algebra product. No associativity or inverse of |N| is needed. -/
abbrev NormalQuotientKernelIdeal : Prop := ∀ (D : FiniteNormalQuotient L Q) (x y : MonoidAlgebra R L),
  x ∈ normalQuotientKernel R D →
    x * y ∈ normalQuotientKernel R D ∧ y * x ∈ normalQuotientKernel R D

end Statements
end MachineProofs.LoopAlgebras
