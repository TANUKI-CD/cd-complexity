module

public import specs.«2609.11588».Algorithm
public import Mathlib.Algebra.Algebra.Basic

/-!
# Scalar extension and coefficient recovery

Source: `sources/2609.11588/main.tex`, Section 3.1 (the fixed coefficient
algebra, equation `eq:coefficient-hypothesis`, and coefficientwise
recovery), and Corollary `cor:one-call`.
The coordinate map induced by a ring homomorphism is the concrete
standard-basis realization of scalar extension. It is not the
Cayley–Dickson involution, and it does not conjugate coefficients.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Section 3.1: apply the coefficient-ring homomorphism to each
standard coordinate. For `algebraMap R S`, this is the natural inclusion
of base-ring inputs into `Aₙ^S`. -/
def mapCoefficients (f : R →+* S) (n : ℕ) (x : Coordinates R n) : Coordinates S n :=
  fun i => f (x i)

/-- Section 3.1: apply an `R`-linear recovery map coefficientwise. -/
def projectCoefficients [Algebra R S] (π : S →ₗ[R] R) (n : ℕ)
    (x : Coordinates S n) : Coordinates R n := fun i => π (x i)

/-- A direct scalar-extension evaluator: include both operands into
the fixed coefficient algebra, run the verified kernel there, and
recover base-ring coefficients with `π`. This definition is a useful
correctness consequence of Section 3.1; the paper's optimized root
evaluates its nonrecursive part directly over `R`. -/
def coefficientMultiply [Algebra R S] (μ : ℕ → R) (half : R)
    (ρ ρinv : ℕ → S) (π : S →ₗ[R] R) (n : ℕ)
    (x y : Coordinates R n) : Coordinates R n :=
  projectCoefficients π n
    (recursiveMultiply (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ ρinv n
      (mapCoefficients (algebraMap R S) n x) (mapCoefficients (algebraMap R S) n y))

namespace Statements

/-- Section 3.1's coefficient hypotheses, including
`eq:coefficient-hypothesis`, supply all inverses used by
Algorithm `alg:multiplication`: a base-ring half and inverse roots at
levels at least three. No invertibility of roots is assumed separately. -/
abbrev ChooseKernelParameters [Algebra R S] (μ : ℕ → R) (ρ : ℕ → S) : Prop :=
  IsUnit (2 : R) → (∀ k : ℕ, 1 ≤ k → IsUnit (μ k)) →
  (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap R S (μ k)) →
  ∃ (half : R) (ρinv : ℕ → S), half * 2 = 1 ∧
    KernelParameters (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ ρinv

/-- Section 3.1: the coordinate inclusion preserves the doubled pair. -/
abbrev MapPair (f : R →+* S) : Prop := ∀ (n : ℕ) (a b : Coordinates R n),
  mapCoefficients f (n + 1) (pair a b) = pair (mapCoefficients f n a) (mapCoefficients f n b)

/-- Section 3.1: inclusion commutes with the first-half projection. -/
abbrev MapLeft (f : R →+* S) : Prop := ∀ (n : ℕ) (x : Coordinates R (n + 1)),
  left (mapCoefficients f (n + 1) x) = mapCoefficients f n (left x)

/-- Section 3.1: inclusion commutes with the second-half projection. -/
abbrev MapRight (f : R →+* S) : Prop := ∀ (n : ℕ) (x : Coordinates R (n + 1)),
  right (mapCoefficients f (n + 1) x) = mapCoefficients f n (right x)

/-- Section 3.1: inclusion preserves zero. -/
abbrev MapZero (f : R →+* S) : Prop := ∀ n : ℕ,
  mapCoefficients f n (0 : Coordinates R n) = 0

/-- Section 3.1: inclusion preserves coordinate addition. -/
abbrev MapAdd (f : R →+* S) : Prop := ∀ (n : ℕ) (x y : Coordinates R n),
  mapCoefficients f n (x + y) = mapCoefficients f n x + mapCoefficients f n y

/-- Section 3.1: inclusion preserves negation. -/
abbrev MapNeg (f : R →+* S) : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  mapCoefficients f n (-x) = -mapCoefficients f n x

/-- Section 3.1: fixed coefficient multiplication extends through `f`. -/
abbrev MapSMul (f : R →+* S) : Prop := ∀ (n : ℕ) (r : R) (x : Coordinates R n),
  mapCoefficients f n (r • x) = f r • mapCoefficients f n x

/-- Section 3.1: scalar multiples of the unit extend to the corresponding
scalar elements of the larger algebra. -/
abbrev MapScalar (f : R →+* S) : Prop := ∀ (n : ℕ) (r : R),
  mapCoefficients f n (scalar n r) = scalar n (f r)

/-- Section 3.1: the standard involution is extended linearly and
commutes with the coordinate inclusion. -/
abbrev MapConjugate (f : R →+* S) : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  mapCoefficients f n (conjugate n x) = conjugate n (mapCoefficients f n x)

/-- Section 3.1: removing the unit coordinate commutes with coefficient
extension, so the root may include either the full operand or its
imaginary part before preparing the recursive kernel input. -/
abbrev MapImaginaryPart (f : R →+* S) : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  mapCoefficients f n (imaginaryPart x) = imaginaryPart (mapCoefficients f n x)

/-- Section 3.1: the Cayley–Dickson product has structure constants
in the base ring, so it commutes with scalar extension. -/
abbrev MapMultiply (f : R →+* S) (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (x y : Coordinates R n),
    mapCoefficients f n (multiply μ n x y) =
      multiply (fun k => f (μ k)) n (mapCoefficients f n x) (mapCoefficients f n y)

/-- Section 3.1: the weighted pairing extends bilinearly with the
same (included) weights. -/
abbrev MapPairing (f : R →+* S) (μ : ℕ → R) : Prop :=
  ∀ (n : ℕ) (x y : Coordinates R n),
    f (pairing μ n x y) =
      pairing (fun k => f (μ k)) n (mapCoefficients f n x) (mapCoefficients f n y)

/-- Section 3.1: the alternating product commutes with scalar extension. -/
abbrev MapAlternating (f : R →+* S) (μ : ℕ → R) (half : R) : Prop :=
  ∀ (n : ℕ) (x y : Coordinates R n),
    mapCoefficients f n (alternating μ half n x y) =
      alternating (fun k => f (μ k)) (f half) n
        (mapCoefficients f n x) (mapCoefficients f n y)

/-- Equation `eq:DH` after scalar extension: the diagonal term `D`
is the inclusion of its base-ring value on base-ring inputs. -/
abbrev MapDiagonal (f : R →+* S) (μ : ℕ → R) (half : R) : Prop :=
  ∀ (n : ℕ) (u v s t : Coordinates R n),
    mapCoefficients f n (diagonal μ half n u v s t) =
      diagonal (fun k => f (μ k)) (f half) n
        (mapCoefficients f n u) (mapCoefficients f n v)
        (mapCoefficients f n s) (mapCoefficients f n t)

/-- Equation `eq:DH` after scalar extension: the mixed term `H` is
the inclusion of its base-ring value on base-ring inputs. -/
abbrev MapMixed (f : R →+* S) (μ : ℕ → R) (half : R) : Prop :=
  ∀ (n : ℕ) (u v s t : Coordinates R n),
    mapCoefficients f n (mixed μ half n u v s t) =
      mixed (fun k => f (μ k)) (f half) n
        (mapCoefficients f n u) (mapCoefficients f n v)
        (mapCoefficients f n s) (mapCoefficients f n t)

/-- Corollary `cor:one-call`, in the paper's lower-level coordinates.
The paper's top level is `n+1`. The projection hypotheses state exactly
that `π₀(r+ρr')=r` and `π₁(r+ρr')=r'`; they are stronger than the single
retraction condition used for a two-call root. Only the plus call is
evaluated. This identity is valid whenever the projections exist;
the recursive algorithm applies it at top levels at least three. -/
abbrev OneCallRoot [Algebra R S] (μ : ℕ → R) (half : R) : Prop := half * 2 = 1 →
  ∀ (n : ℕ) (ρ : S) (π₀ π₁ : S →ₗ[R] R),
    ρ * ρ = algebraMap R S (μ (n + 1)) →
    (∀ r r' : R, π₀ (algebraMap R S r + ρ * algebraMap R S r') = r) →
    (∀ r r' : R, π₁ (algebraMap R S r + ρ * algebraMap R S r') = r') →
    ∀ (u v s t : Coordinates R n) (γ δ : R),
      IsImaginary u → IsImaginary v → IsImaginary s → IsImaginary t →
      let Z := alternating (fun k => algebraMap R S (μ k)) (algebraMap R S half) n
        (mapCoefficients (algebraMap R S) n u + ρ • mapCoefficients (algebraMap R S) n s)
        (mapCoefficients (algebraMap R S) n v + ρ • mapCoefficients (algebraMap R S) n t)
      alternating μ half (n + 1) (pair u (scalar n γ + s)) (pair v (scalar n δ + t)) =
        pair
          (projectCoefficients π₀ n Z + μ (n + 1) • (δ • s - γ • t))
          (scalar n (pairing μ n s v - pairing μ n t u) + δ • u - γ • v -
            projectCoefficients π₁ n Z)

/-- Section 3.1: `π(1)=1` and `R`-linearity imply `π(r·1)=r`, so
the base-ring inclusion is a split injection. -/
abbrev RetractsScalars [Algebra R S] (π : S →ₗ[R] R) : Prop := π 1 = 1 →
  ∀ r : R, π (algebraMap R S r) = r

/-- Section 3.1: the coefficientwise recovery map recovers every
included base-ring coordinate vector. -/
abbrev ProjectMap [Algebra R S] (π : S →ₗ[R] R) : Prop := π 1 = 1 →
  ∀ (n : ℕ) (x : Coordinates R n),
    projectCoefficients π n (mapCoefficients (algebraMap R S) n x) = x

/-- Section 3.1 and Proposition `prop:correctness`: correctness of
the direct scalar-extension evaluator specified above. The root
projection is a consequence of the retraction condition, rather than
an assumption that its computed output happens to lie in the base ring. -/
abbrev CoefficientMultiplyCorrect [Algebra R S] (μ : ℕ → R) (half : R)
    (ρ ρinv : ℕ → S) (π : S →ₗ[R] R) : Prop := π 1 = 1 →
  KernelParameters (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ ρinv →
  ∀ (n : ℕ) (x y : Coordinates R n),
    coefficientMultiply μ half ρ ρinv π n x y = multiply μ n x y

end Statements
end MachineProofs.CayleyDickson
