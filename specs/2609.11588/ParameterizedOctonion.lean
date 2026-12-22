module

public import specs.«2609.11588».TowerScaling
public import specs.«2609.11588».OctonionRank
public import specs.«2609.11588».Fields

/-!
# Transporting the 72-product octonion formula

Source: `sources/literature/FastCD2026/paper.pdf`, proof of
Corollary 4.3. The complex scalings satisfy `τ_k²=-μ_k`, and
the maps `D₃,D₃⁻¹` are fixed real-linear coordinate changes.
They preserve the imaginary subspaces and add no separate
input-dependent products to Proposition 3.1's 72-term formula.
The exact standard-tower addition and halving counts are not
asserted for the transported formula.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

/-- The source's choices of nonzero complex square roots
`τ_k²=-μ_k` and their actual multiplicative inverses, for any
fixed tower of nonzero real doubling parameters. -/
abbrev RealStandardizingScalings : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → ∃ τ τinv : ℕ → ℂ,
    ∀ k : ℕ, 1 ≤ k → τ k ≠ 0 ∧ τ k * τ k = -(μ k : ℂ) ∧ τ k * τinv k = 1

/-- The transported complex octonion leaf for arbitrary
nonzero real parameters still has a 72-term real bilinear
decomposition, with separate real-linear forms in both inputs. -/
abbrev ParameterizedComplexOctonionRank : Prop := ∀ μ : ℕ → ℝ,
  (∀ k : ℕ, 1 ≤ k → μ k ≠ 0) → Arithmetic.HasBilinearRankAtMost (R := ℝ)
    (fun x y : Fin 7 → ℂ => alternating (fun k => (μ k : ℂ)) (1 / 2) 3
      (octonionInsert x) (octonionInsert y)) 72

end MachineProofs.CayleyDickson.Statements
