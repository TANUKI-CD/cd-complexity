module

public import specs.«2609.11588».Coefficients
public import specs.«2609.11588».CoordinateModules
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# The source tensor products in actual program coordinates

Source: `sources/2609.11588/main.tex`, Section 3.1, the definitions
`A_n^S=A_n⊗_R S`, `V_n^S=V_n⊗_R S`, their standard coordinates,
the coefficient-linear involution, and coefficient recovery by π.

This file uses Mathlib's actual tensor product. On a pure tensor
`a⊗s`, the coordinate identification is `s * algebraMap(a_i)`.
Mathlib's S-linear base change puts S first; the paper-order map
uses the canonical factor exchange and is recorded as R-linear.
Its compatibility with the natural right S action is explicit.
The finite index set supplies the equivalence; S need not be
finite over R for these structural identifications.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u v
variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- The canonical S-linear finite-coordinate identification
`S⊗_R A_n ≃ S^(2^n)`, with the coefficient factor first. -/
noncomputable def scalarExtensionLeftCoordinates (n : ℕ) :
    TensorProduct R S (Coordinates R n) ≃ₗ[S] Coordinates S n := by
  classical
  exact TensorProduct.piScalarRight R S S (Fin n → Bool)

/-- The paper's tensor-factor order `A_n⊗_R S`, followed by
the same standard coordinate identification. -/
noncomputable def scalarExtensionCoordinates (n : ℕ) :
    TensorProduct R (Coordinates R n) S ≃ₗ[R] Coordinates S n :=
  (TensorProduct.comm R (Coordinates R n) S).trans
    ((scalarExtensionLeftCoordinates R S n).restrictScalars R)

/-- The natural right S action on the paper-order tensor
product: `a⊗t ↦ a⊗(s*t)`, extended R-linearly. -/
noncomputable def scalarExtensionRightScalar (n : ℕ) (s : S) :
    TensorProduct R (Coordinates R n) S →ₗ[R] TensorProduct R (Coordinates R n) S :=
  TensorProduct.map LinearMap.id (s • (LinearMap.id : S →ₗ[R] S))

variable {R S}

namespace Statements

/-- Section 3.1's standard coordinates of the actual pure
tensor, with S coefficients fixed by the source involution. -/
abbrev ScalarExtensionPureTensors : Prop :=
  ∀ (n : ℕ) (a : Coordinates R n) (s : S),
    scalarExtensionCoordinates R S n (TensorProduct.tmul R a s) =
      s • mapCoefficients (algebraMap R S) n a

/-- The explicit inverse in the standard basis: a coefficient
array is the sum of its basis vectors tensored with its S entries. -/
abbrev ScalarExtensionInverseBasis : Prop := ∀ (n : ℕ) (x : Coordinates S n),
  (scalarExtensionCoordinates R S n).symm x =
    ∑ i : Fin n → Bool, TensorProduct.tmul R (coordinateModuleBasis R n i) (x i)

/-- The paper's base-ring inclusion `a↦a⊗1` is exactly the
already specified coefficientwise algebraMap inclusion. -/
abbrev ScalarExtensionInclusion : Prop := ∀ (n : ℕ) (a : Coordinates R n),
  scalarExtensionCoordinates R S n (TensorProduct.tmul R a 1) =
    mapCoefficients (algebraMap R S) n a

/-- The paper-order identification intertwines the natural
right S action with the coordinate S action, in addition to
being R-linear. -/
abbrev ScalarExtensionRightScalars : Prop :=
  ∀ (n : ℕ) (s : S) (z : TensorProduct R (Coordinates R n) S),
    scalarExtensionCoordinates R S n (scalarExtensionRightScalar R S n s z) =
      s • scalarExtensionCoordinates R S n z

/-- Coefficientwise π on the actual tensor: the pure tensor
`a⊗s` recovers `π(s)a`. In particular π(1)=1 recovers every
base-ring operand included by `a↦a⊗1`. -/
abbrev ScalarExtensionRecovery : Prop :=
  ∀ (π : S →ₗ[R] R) (n : ℕ) (a : Coordinates R n) (s : S),
    projectCoefficients π n
      (scalarExtensionCoordinates R S n (TensorProduct.tmul R a s)) = π s • a

/-- Section 3.1's extension of a bilinear operation. Compatibility
on base-ring operands determines a unique operation on the actual
tensor product. The conclusion includes its S-bilinearity under
the natural right scalar action, not only its R-bilinearity. -/
abbrev ScalarExtensionBilinear : Prop := ∀ (n : ℕ)
  (f : Coordinates R n →ₗ[R] Coordinates R n →ₗ[R] Coordinates R n)
  (g : Coordinates S n →ₗ[S] Coordinates S n →ₗ[S] Coordinates S n),
  (∀ a b, mapCoefficients (algebraMap R S) n (f a b) =
    g (mapCoefficients (algebraMap R S) n a) (mapCoefficients (algebraMap R S) n b)) →
  ∃! P : TensorProduct R (Coordinates R n) S →ₗ[R]
      TensorProduct R (Coordinates R n) S →ₗ[R] TensorProduct R (Coordinates R n) S,
    (∀ a b s t, P (TensorProduct.tmul R a s) (TensorProduct.tmul R b t) =
      TensorProduct.tmul R (f a b) (s * t)) ∧
    (∀ x y, scalarExtensionCoordinates R S n (P x y) =
      g (scalarExtensionCoordinates R S n x) (scalarExtensionCoordinates R S n y)) ∧
    ∀ s x y,
      P (scalarExtensionRightScalar R S n s x) y = scalarExtensionRightScalar R S n s (P x y) ∧
      P x (scalarExtensionRightScalar R S n s y) = scalarExtensionRightScalar R S n s (P x y)

/-- The actual tensor-product multiplication, characterized on
pure tensors by `(a⊗s)(b⊗t)=(ab)⊗st`, agrees with the product
executed in S-valued standard coordinates. No associativity of
the Cayley–Dickson algebra is assumed. -/
abbrev ScalarExtensionMultiplication : Prop := ∀ (μ : ℕ → R) (n : ℕ),
  ∃! P : TensorProduct R (Coordinates R n) S →ₗ[R]
      TensorProduct R (Coordinates R n) S →ₗ[R] TensorProduct R (Coordinates R n) S,
    (∀ a b s t, P (TensorProduct.tmul R a s) (TensorProduct.tmul R b t) =
      TensorProduct.tmul R (multiply μ n a b) (s * t)) ∧
    (∀ x y, scalarExtensionCoordinates R S n (P x y) =
      multiply (fun k => algebraMap R S (μ k)) n
        (scalarExtensionCoordinates R S n x) (scalarExtensionCoordinates R S n y)) ∧
    ∀ s x y,
      P (scalarExtensionRightScalar R S n s x) y = scalarExtensionRightScalar R S n s (P x y) ∧
      P x (scalarExtensionRightScalar R S n s y) = scalarExtensionRightScalar R S n s (P x y)

/-- The coefficient-linear source involution has a unique
extension from `a⊗s ↦ conjugate(a)⊗s`. The coefficient s is
fixed, including when S is the complex coefficient algebra. -/
abbrev ScalarExtensionConjugation : Prop := ∀ n : ℕ,
  ∃! C : TensorProduct R (Coordinates R n) S →ₗ[R] TensorProduct R (Coordinates R n) S,
    (∀ a s, C (TensorProduct.tmul R a s) = TensorProduct.tmul R (conjugate n a) s) ∧
    ∀ z, scalarExtensionCoordinates R S n (C z) =
      conjugate n (scalarExtensionCoordinates R S n z)

/-- The commutator-defined alternating product also extends
to the actual tensor product, with the same coefficient half.
The identity holds on the full coordinate module; its restriction
to the imaginary subspace is the source's extended ×ₙ. -/
abbrev ScalarExtensionAlternating : Prop := ∀ (μ : ℕ → R) (half : R) (n : ℕ),
  ∃! P : TensorProduct R (Coordinates R n) S →ₗ[R]
      TensorProduct R (Coordinates R n) S →ₗ[R] TensorProduct R (Coordinates R n) S,
    (∀ a b s t, P (TensorProduct.tmul R a s) (TensorProduct.tmul R b t) =
      TensorProduct.tmul R (alternating μ half n a b) (s * t)) ∧
    (∀ x y, scalarExtensionCoordinates R S n (P x y) =
      alternating (fun k => algebraMap R S (μ k)) (algebraMap R S half) n
        (scalarExtensionCoordinates R S n x) (scalarExtensionCoordinates R S n y)) ∧
    ∀ s x y,
      P (scalarExtensionRightScalar R S n s x) y = scalarExtensionRightScalar R S n s (P x y) ∧
      P x (scalarExtensionRightScalar R S n s y) = scalarExtensionRightScalar R S n s (P x y)

/-- The source pairing extended S-bilinearly, on the actual
tensor product, has the same weighted coordinate formula.
Its diagonal is therefore the scalar-extended quadratic form. -/
abbrev ScalarExtensionPairing : Prop := ∀ (μ : ℕ → R) (n : ℕ),
  ∃! B : TensorProduct R (Coordinates R n) S →ₗ[R]
      TensorProduct R (Coordinates R n) S →ₗ[R] S,
    (∀ a b s t, B (TensorProduct.tmul R a s) (TensorProduct.tmul R b t) =
      algebraMap R S (pairing μ n a b) * (s * t)) ∧
    (∀ x y, B x y = pairing (fun k => algebraMap R S (μ k)) n
      (scalarExtensionCoordinates R S n x) (scalarExtensionCoordinates R S n y)) ∧
    ∀ s x y,
      B (scalarExtensionRightScalar R S n s x) y = s * B x y ∧
      B x (scalarExtensionRightScalar R S n s y) = s * B x y

/-- The source Vₙ⊗_R S has exactly the S-valued nonunit
coordinates. The diagram with its actual inclusion into Aₙ⊗_R S
commutes on every tensor, not only on basis elements. Here Vₙ
is represented by its zero-scalar-coordinate submodule; under
invertibility of two this is the source's conjugate(x)=−x space.
No flatness assumption on S is needed for this split submodule. -/
abbrev ImaginaryScalarExtensionEquivalence : Prop := ∀ n : ℕ,
  ∃ e : TensorProduct R (imaginaryCoordinateSubmodule R n) S ≃ₗ[R]
      imaginaryCoordinateSubmodule S n,
    (∀ a s, (e (TensorProduct.tmul R a s)).val =
      s • mapCoefficients (algebraMap R S) n a.val) ∧
    ∀ z, (e z).val = scalarExtensionCoordinates R S n
      (TensorProduct.map (imaginaryCoordinateSubmodule R n).subtype LinearMap.id z)

/-- Under the paper's inverse-of-two hypothesis, the image of
the actual Vₙ⊗_R S inclusion is exactly the imaginary subspace
in S-valued coordinates, including at level zero. -/
abbrev ScalarExtensionImaginaryRange : Prop := ∀ half : R,
  half * 2 = 1 → ∀ (n : ℕ) (z : TensorProduct R (Coordinates R n) S),
    IsImaginary (scalarExtensionCoordinates R S n z) ↔
      z ∈ LinearMap.range
        (TensorProduct.map (imaginaryCoordinateSubmodule R n).subtype (LinearMap.id : S →ₗ[R] S))

end Statements
end MachineProofs.CayleyDickson
