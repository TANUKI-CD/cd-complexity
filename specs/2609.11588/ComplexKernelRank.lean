module

public import specs.«2609.11588».StandardBenchmarkRank
public import specs.«2609.11588».ParameterizedOctonion
public import specs.Arithmetic.ComplexPorts

/-!
# Real bilinear rank of the complex kernels

Source: `sources/literature/FastCD2026/paper.pdf`, proof of
Corollary 4.3, the complex-kernel rank count `M₂=18` and
`M_k=(36k-81)2^(k-2)+18` for `k≥3`, including arbitrary
nonzero real doubling parameters. Real-port extraction gives
the standard kernel's actual product decomposition. The source
diagonal complex coordinate changes transport that decomposition
to the prescribed parameters without adding real products.

The input arrays below contain only nonunit complex coordinates;
the output is the literal alternating product in full tower coordinates.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

open Arithmetic
universe u

/-- The alternating map on stored nonunit coordinates is a
bundled bilinear map, before inserting the output's zero unit. -/
abbrev PackedAlternatingBilinearMap {R : Type u} [CommRing R] : Prop :=
  ∀ (μ : ℕ → R) (half : R) (n : ℕ),
    ∃ f : (NonunitIndex n → R) →ₗ[R] (NonunitIndex n → R) →ₗ[R] (NonunitIndex n → R),
      ∀ x y, f x y = restrictNonunit n (alternating μ half n (insertNonunit n x) (insertNonunit n y))

/-- The actual standard complex kernel, interpreted as a map
on complex coordinate arrays, has a real bilinear decomposition
with its exact number of actual real variable products. -/
abbrev StandardComplexKernelBilinearRank : Prop :=
  ∀ (choices : StandardComplexKernelChoices) (n : ℕ),
    HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℂ =>
      alternating (fun _ => (-1 : ℂ)) (1 / 2) n (insertNonunit n x) (insertNonunit n y))
      (standardComplexKernelProgram choices n).variableProducts

/-- The source's exact complex-kernel product budget gives
the corresponding real rank bounds for the standard parameters. -/
abbrev StandardComplexKernelClosedRanks : Prop :=
  HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex 2 → ℂ =>
    alternating (fun _ => (-1 : ℂ)) (1 / 2) 2 (insertNonunit 2 x) (insertNonunit 2 y)) 18 ∧
  ∀ n : ℕ, 3 ≤ n → HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℂ =>
    alternating (fun _ => (-1 : ℂ)) (1 / 2) n (insertNonunit n x) (insertNonunit n y))
    (((36 * (n : ℤ) - 81) * 2 ^ (n - 2) + 18).toNat)

/-- The source's diagonal parameter changes transport real
bilinear decompositions on the imaginary complex coordinate space. -/
abbrev ComplexAlternatingRankTransport : Prop :=
  ∀ (τ τinv μ ν : ℕ → ℂ) (n r : ℕ),
    (∀ k : ℕ, 1 ≤ k → k ≤ n → τ k * τinv k = 1) →
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ν k * (τ k * τ k) = μ k) →
    HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℂ =>
      alternating ν (1 / 2) n (insertNonunit n x) (insertNonunit n y)) r →
    HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℂ =>
      alternating μ (1 / 2) n (insertNonunit n x) (insertNonunit n y)) r

/-- Corollary 4.3's complex-kernel bound for every fixed tower
of nonzero real parameters: eighteen products at level two,
and the octonion-based source formula at every level at least three. -/
abbrev ParameterizedComplexKernelRanks : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) →
  HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex 2 → ℂ =>
    alternating (fun k => (μ k : ℂ)) (1 / 2) 2 (insertNonunit 2 x) (insertNonunit 2 y)) 18 ∧
  ∀ n : ℕ, 3 ≤ n → HasBilinearRankAtMost (R := ℝ) (fun x y : NonunitIndex n → ℂ =>
    alternating (fun k => (μ k : ℂ)) (1 / 2) n (insertNonunit n x) (insertNonunit n y))
    (((36 * (n : ℤ) - 81) * 2 ^ (n - 2) + 18).toNat)

end MachineProofs.CayleyDickson.Statements
