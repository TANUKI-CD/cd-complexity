module

public import specs.Arithmetic.Bilinear
public import specs.«2609.11588».RootProgram

/-!
# Bilinear decompositions of Cayley--Dickson multiplication

Source: `sources/2609.11588/main.tex`, Corollary `thm:rank` and
its proof's normal form. The actual uniform program already checked
in `RootProgram.lean` supplies the decompositions below. Its counts
are larger than the source's optimized bounds: this file proves the
quasilinear rank consequence and an explicit bound for that uniform
program. The sharp formulas from the optimized programs are
specified separately in `SharpRank.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic
universe u v
variable {R : Type u} [CommRing R]

/-- The multiplication tensor is a bilinear map on the standard
free coordinate modules. No invertibility hypothesis is needed
for bilinearity of the defining Cayley--Dickson product. -/
abbrev MultiplicationBilinearMap : Prop := ∀ (μ : ℕ → R) (n : ℕ),
  ∃ f : Coordinates R n →ₗ[R] Coordinates R n →ₗ[R] Coordinates R n,
    ∀ x y, f x y = multiply μ n x y

/-- A decomposition extracted from the fully expanded uniform
base-ring multiplication program. The number of terms equals its
actual product count: the recursive kernel's count plus the four
uniform root product families. This is not the optimized count. -/
abbrev MultiplicationProgramBilinearRank (S : Type v) [CommRing S] [Algebra R S] : Prop :=
  ∀ (model : CoefficientModel R S) (μ : ℕ → R) (half : R)
    (ρ ρinv : ℕ → S) (π : S →ₗ[R] R), half * 2 = 1 →
    KernelParameters (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ ρinv → π 1 = 1 →
    ∀ n : ℕ, HasBilinearRankAtMost (R := R) (multiply μ n)
      (3 * model.dimension ^ 2 * (n - 1) * 2 ^ n + 4 * 2 ^ n)

/-- The `O(N log N)` bilinear-complexity conclusion in
Corollary `thm:rank`, with the full original fixed-coefficient-algebra
hypotheses. The constant is independent of the level and inputs.
The sharper separate two-call and one-call rank formulas are
proved separately through `SharpRank.lean`. -/
abbrev QuasilinearBilinearComplexity (S : Type v) [CommRing S] [Algebra R S]
    [Module.Finite R S] : Prop :=
  ∀ μ : ℕ → R, IsUnit (2 : R) →
    (∀ k : ℕ, 1 ≤ k → IsUnit (μ k)) →
    (∃ (ρ : ℕ → S) (π : S →ₗ[R] R),
      (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap R S (μ k)) ∧ π 1 = 1) →
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      HasBilinearRankAtMost (R := R) (multiply μ n) (C * n * 2 ^ n)

end MachineProofs.CayleyDickson.Statements
