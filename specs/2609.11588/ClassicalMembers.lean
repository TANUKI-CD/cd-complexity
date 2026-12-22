module

public import specs.«2609.11588».Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Quaternion

/-!
# The familiar first members of the standard real tower

Source: `sources/2609.11588/main.tex`, the first paragraph of the
introduction: A₀=R, A₁≅ℂ, A₂≅ℍ and A₃≅𝕆. The coordinate maps below use
the source's recursively concatenated basis order. The quaternion
identification is valid over every commutative base ring. The octonion
target is explicitly the usual doubling of that quaternion algebra,
with its actual nonassociative product, rather than the pointwise
product on its underlying pair type.

The equivalences are linear and preserve the unit, multiplication and
conjugation. The source algebras retain the `multiply` operation from
Basic.lean; their coordinate function types are not given the wrong
pointwise algebra product.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u
variable {R : Type u} [CommRing R]

/-- A₀(R)=R: evaluate at the unique zero-bit standard index. -/
def classicalScalarCoordinates (x : Coordinates R 0) : R := x Fin.elim0

/-- A₁(ℝ): the scalar and imaginary coordinates become the real
and imaginary parts of a complex number. -/
def classicalComplexCoordinates (x : Coordinates ℝ 1) : ℂ :=
  ⟨left x Fin.elim0, right x Fin.elim0⟩

/-- Recover the source coordinates of a complex number. -/
def classicalComplexInverse (z : ℂ) : Coordinates ℝ 1 :=
  pair (fun _ => z.re) (fun _ => z.im)

/-- A₂(R): the source order is 1,i,j,ij. The four fields are
the actual coordinates of Mathlib's quaternion algebra over R. -/
def classicalQuaternionCoordinates (x : Coordinates R 2) : Quaternion R :=
  ⟨left (left x) Fin.elim0, right (left x) Fin.elim0,
    left (right x) Fin.elim0, right (right x) Fin.elim0⟩

/-- Recover the two successive source pairs from a quaternion. -/
def classicalQuaternionInverse (q : Quaternion R) : Coordinates R 2 :=
  pair (pair (fun _ => q.re) (fun _ => q.imI))
    (pair (fun _ => q.imJ) (fun _ => q.imK))

/-- The usual quaternion-pair module underlying the octonions.
Over ℝ the product below is the standard real octonion product. -/
abbrev ClassicalOctonion (R : Type u) [CommRing R] := Quaternion R × Quaternion R

/-- The usual octonion doubling product: (a,b)(c,d) is
(ac−d*b, da+bc*). The order of the quaternion factors matters. -/
def classicalOctonionMultiply (x y : ClassicalOctonion R) : ClassicalOctonion R :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

/-- The standard octonion conjugation (a,b)*=(a*,−b). -/
def classicalOctonionConjugate (x : ClassicalOctonion R) : ClassicalOctonion R :=
  (star x.1, -x.2)

/-- A₃(R): each of the two source halves is a quaternion. -/
def classicalOctonionCoordinates (x : Coordinates R 3) : ClassicalOctonion R :=
  (classicalQuaternionCoordinates (left x), classicalQuaternionCoordinates (right x))

/-- Recover the source's eight coordinates from the two quaternions. -/
def classicalOctonionInverse (z : ClassicalOctonion R) : Coordinates R 3 :=
  pair (classicalQuaternionInverse z.1) (classicalQuaternionInverse z.2)

namespace Statements

/-- The source's initial algebra A₀=R is literally the scalar ring,
with the inverse given by its scalar coordinate insertion. -/
abbrev ClassicalScalarEquivalence : Prop :=
  ∃ E : Coordinates R 0 ≃ₗ[R] R,
    (∀ x, E x = classicalScalarCoordinates x) ∧
    (∀ r, E.symm r = scalar 0 r) ∧
    E (unitVector 0) = 1 ∧
    (∀ (μ : ℕ → R) x y, E (multiply μ 0 x y) = E x * E y) ∧
    ∀ x, E (conjugate 0 x) = E x

/-- The introductory A₁(ℝ)≅ℂ, for the literal complex numbers.
The displayed forward and inverse maps fix the basis convention. -/
abbrev ClassicalComplexEquivalence : Prop :=
  ∃ E : Coordinates ℝ 1 ≃ₗ[ℝ] ℂ,
    (∀ x, E x = classicalComplexCoordinates x) ∧
    (∀ z, E.symm z = classicalComplexInverse z) ∧
    E (unitVector 1) = 1 ∧
    (∀ x y, E (multiply (fun _ => (-1 : ℝ)) 1 x y) = E x * E y) ∧
    ∀ x, E (conjugate 1 x) = star (E x)

/-- The introductory A₂(ℝ)≅ℍ, generalized to any commutative R.
The target has Mathlib's actual quaternion product and conjugation. -/
abbrev ClassicalQuaternionEquivalence : Prop :=
  ∃ E : Coordinates R 2 ≃ₗ[R] Quaternion R,
    (∀ x, E x = classicalQuaternionCoordinates x) ∧
    (∀ z, E.symm z = classicalQuaternionInverse z) ∧
    E (unitVector 2) = 1 ∧
    (∀ x y, E (multiply (fun _ => (-1 : R)) 2 x y) = E x * E y) ∧
    ∀ x, E (conjugate 2 x) = star (E x)

/-- The introductory A₃(ℝ)≅𝕆: its eight source coordinates
identify with the usual doubling of the actual quaternion algebra.
The target unit is (1,0), not the pointwise pair-ring unit (1,1).
The statement also holds over any commutative R. -/
abbrev ClassicalOctonionEquivalence : Prop :=
  ∃ E : Coordinates R 3 ≃ₗ[R] ClassicalOctonion R,
    (∀ x, E x = classicalOctonionCoordinates x) ∧
    (∀ z, E.symm z = classicalOctonionInverse z) ∧
    E (unitVector 3) = (1, 0) ∧
    (∀ x y, E (multiply (fun _ => (-1 : R)) 3 x y) =
      classicalOctonionMultiply (E x) (E y)) ∧
    ∀ x, E (conjugate 3 x) = classicalOctonionConjugate (E x)

end Statements
end MachineProofs.CayleyDickson
