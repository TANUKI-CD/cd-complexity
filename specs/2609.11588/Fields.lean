module

public import specs.«2609.11588».Main
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Ring.Parity

/-!
# Field specializations of quasilinear multiplication

Source: `sources/2609.11588/main.tex`, Corollary `cor:field-real`
and its proof. This file covers the time/storage assertions for a
common finite field extension, arbitrary nonzero real parameters,
and every finite field of odd characteristic. The corollary's sharper
tensor-rank bounds are separate claims, not consequences asserted here.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u v

/-- The uniform family of actual base-ring programs in Corollaries
`cor:quasilinear` and `cor:field-real`, retaining the separated-product
certificate in addition to arithmetic time and auxiliary storage. -/
abbrev HasQuasilinearPrograms {R : Type u} [CommRing R] (μ : ℕ → R) : Prop :=
  ∃ C_time C_space : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ p : Arithmetic.Program R (Bool × (Fin n → Bool)) (Fin n → Bool),
      p.Computes (fun input => multiply μ n (fun i => input (false, i)) (fun i => input (true, i))) ∧
      p.SeparatedProducts ∧ p.cost ≤ C_time * n * 2 ^ n ∧ p.auxiliaryStorage ≤ C_space * 2 ^ n

/-- The explicit complex root in the proof of `cor:field-real`:
use the nonnegative real square root for nonnegative parameters,
and `i sqrt(-r)` for negative parameters. It also gives zero at zero. -/
noncomputable def realCoefficientRoot (r : ℝ) : ℂ :=
  if 0 ≤ r then (Real.sqrt r : ℂ) else Complex.I * (Real.sqrt (-r) : ℂ)

namespace Statements

/-- The coefficient projection required by the main theorem always
exists for a field extension: a nonzero vector `1` has a linear form
taking value one. This does not require finite degree. -/
abbrev FieldRetraction (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] : Prop :=
  ∃ π : K →ₗ[F] F, π 1 = 1

/-- Time and storage part of `cor:field-real`, for a common finite
extension containing square roots of every parameter at levels ≥ 3. -/
abbrev FieldExtensionResources (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] [Module.Finite F K] : Prop :=
  ∀ μ : ℕ → F, ringChar F ≠ 2 → (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
    (∃ ρ : ℕ → K, ∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap F K (μ k)) →
      HasQuasilinearPrograms μ

/-- The two cases of the source's explicit real-parameter root both
square to the included parameter, with no sign restriction needed. -/
abbrev RealCoefficientRootSquare : Prop := ∀ r : ℝ,
  realCoefficientRoot r * realCoefficientRoot r = algebraMap ℝ ℂ r

/-- Real-parameter time/storage assertion of `cor:field-real`.
The one fixed coefficient extension is `ℂ/ℝ`, independent of level. -/
abbrev RealTowerResources : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → HasQuasilinearPrograms μ

/-- Elementary exponent identity used in the finite-field argument
in `cor:field-real`: `(q²-1)/2` is a multiple of `q-1` for odd `q`.
The expression `q²/2` is its natural-number version. -/
abbrev QuadraticSquareExponent : Prop := ∀ q : ℕ, q % 2 = 1 →
  q ^ 2 / 2 = (q - 1) * ((q + 1) / 2)

/-- Every element of a finite field becomes a square in a quadratic
extension, as used in the proof of `cor:field-real`. The extension's
cardinality is `q²` and the source field has odd characteristic. -/
abbrev FiniteQuadraticSquares (F : Type u) (K : Type v) [Field F] [Field K]
    [Finite F] [Finite K] [Algebra F K] [Module.Finite F K] : Prop :=
  ringChar F ≠ 2 → Module.finrank F K = 2 → ∀ a : F, IsSquare (algebraMap F K a)

/-- Finite-field time/storage assertion of `cor:field-real`, for
every odd-characteristic finite field and every nonzero parameter
sequence. The proof uses one fixed quadratic extension for all levels. -/
abbrev FiniteFieldTowerResources (F : Type u) [Field F] [Finite F] : Prop :=
  ringChar F ≠ 2 → ∀ μ : ℕ → F,
    (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → HasQuasilinearPrograms μ

/-- A square root of a nonsquare base-field element is linearly
independent from `1`, as used in the one-call part of `cor:field-real`.
The assertion is valid in any field extension, not only degree two. -/
abbrev NonsquareRootIndependent (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Prop := ∀ (a : F) (ρ : K), ¬IsSquare a →
  ρ * ρ = algebraMap F K a → LinearIndependent F (![1, ρ] : Fin 2 → K)

/-- The one-call projections in `cor:field-real` exist whenever the
top parameter is a nonsquare. Their values on `r+ρs` are the required
base-field coefficients; no additional property of a chosen basis is assumed. -/
abbrev NonsquareRootProjections (F : Type u) (K : Type v) [Field F] [Field K]
    [Algebra F K] : Prop := ∀ (a : F) (ρ : K), ¬IsSquare a → ρ * ρ = algebraMap F K a →
  ∃ π₀ π₁ : K →ₗ[F] F, ∀ r s : F,
    π₀ (algebraMap F K r + ρ * algebraMap F K s) = r ∧
    π₁ (algebraMap F K r + ρ * algebraMap F K s) = s

/-- The three-product quadratic-coefficient identity in the proof of
`cor:field-real`. The three variable products are `a₁b₁`, `a₂b₂`, and
`(a₁+a₂)(b₁+b₂)`, with fixed coefficients `1-ρ`, `ε-ρ`, and `ρ`. -/
abbrev QuadraticThreeProducts {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (ε : R) (ρ : S) : Prop := ρ * ρ = algebraMap R S ε → ∀ a₁ a₂ b₁ b₂ : R,
  (algebraMap R S a₁ + algebraMap R S a₂ * ρ) *
    (algebraMap R S b₁ + algebraMap R S b₂ * ρ) =
    algebraMap R S (a₁ * b₁) * (1 - ρ) + algebraMap R S (a₂ * b₂) * (algebraMap R S ε - ρ) +
      algebraMap R S ((a₁ + a₂) * (b₁ + b₂)) * ρ

/-- The last finite-field assertion of `cor:field-real`: minus one
is a square exactly when the odd field cardinality is `1 mod 4`.
Consequently its nonsquare case is exactly `3 mod 4`. -/
abbrev FiniteFieldNegOneSquare (F : Type u) [Field F] [Finite F] : Prop :=
  ringChar F ≠ 2 → (IsSquare (-1 : F) ↔ Nat.card F % 4 = 1) ∧
    (¬IsSquare (-1 : F) ↔ Nat.card F % 4 = 3)

end Statements
end MachineProofs.CayleyDickson
