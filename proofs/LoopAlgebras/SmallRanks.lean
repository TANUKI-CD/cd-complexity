module

public import specs.LoopAlgebras.SmallRanks
public import proofs.LoopAlgebras.BilinearComplexity
public import proofs.«2609.11588».ClassicalMembers
public import Mathlib.Analysis.Complex.Basic

/-! Proofs of the small-rank statements specified in
`specs/LoopAlgebras/SmallRanks.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

open Arithmetic

theorem complex_real_complexity : Statements.ComplexRealComplexity := by
  obtain ⟨E, -, -, -, hmul, -⟩ := CayleyDickson.Proofs.classical_complex_equivalence
  have hiso := bilinear_complexity_isomorphism (F := ℝ)
    (CayleyDickson.multiply (fun _ => (-1 : ℝ)) 1) (fun a b : ℂ => a * b) E hmul
  show bilinearComplexity ℝ (CayleyDickson.multiply (fun _ => (-1 : ℝ)) 1) = 3
  rw [hiso]
  -- three products suffice
  have hthree : HasBilinearRankAtMost (R := ℝ) (fun a b : ℂ => a * b) 3 := by
    refine ⟨![Complex.reLm, Complex.imLm, Complex.reLm + Complex.imLm],
      ![Complex.reLm, Complex.imLm, Complex.reLm + Complex.imLm],
      ![1 - Complex.I, -1 - Complex.I, Complex.I], fun a b => ?_⟩
    simp only [Fin.sum_univ_three]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  -- two products do not
  have htwo : ¬ HasBilinearRankAtMost (R := ℝ) (fun a b : ℂ => a * b) 2 := by
    rintro ⟨L, M, w, h⟩
    obtain ⟨a, ha0, ha⟩ : ∃ a : ℂ, a ≠ 0 ∧ L 0 a = 0 := by
      by_cases hL : L 0 1 = 0 ∧ L 0 Complex.I = 0
      · exact ⟨1, one_ne_zero, hL.1⟩
      · refine ⟨(L 0 Complex.I : ℂ) - (L 0 1 : ℂ) * Complex.I, ?_, ?_⟩
        · intro h0
          apply hL
          have hre := congrArg Complex.re h0
          have him := congrArg Complex.im h0
          simp at hre him
          exact ⟨him, hre⟩
        · have : (L 0 Complex.I : ℂ) - (L 0 1 : ℂ) * Complex.I =
              (L 0 Complex.I) • (1 : ℂ) - (L 0 1) • Complex.I := by
            simp [Complex.ext_iff]
          rw [this, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          ring
    have hone : ∀ b : ℂ, a * b = (L 1 a * M 1 b) • w 1 := by
      intro b
      have hab := h a b
      simp only at hab
      rw [hab, Fin.sum_univ_two, ha, zero_mul, zero_smul, zero_add]
    have h1 := hone a⁻¹
    have hI := hone (a⁻¹ * Complex.I)
    rw [mul_inv_cancel₀ ha0] at h1
    rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul] at hI
    set c1 := L 1 a * M 1 a⁻¹
    set c2 := L 1 a * M 1 (a⁻¹ * Complex.I)
    have hc1 : c1 ≠ 0 := by
      intro h0; rw [h0, zero_smul] at h1; exact one_ne_zero h1
    have hw : w 1 = (c1⁻¹ : ℝ) • (1 : ℂ) := by
      rw [h1, smul_smul, inv_mul_cancel₀ hc1, one_smul]
    rw [hw, smul_smul] at hI
    have := congrArg Complex.im hI
    simp at this
  have hex : ∃ r, HasBilinearRankAtMost (R := ℝ) (fun a b : ℂ => a * b) r := ⟨3, hthree⟩
  have hle := bilinear_complexity_le_iff (F := ℝ) _ hex
  apply le_antisymm ((hle.2 3).2 hthree)
  by_contra hlt
  push Not at hlt
  exact htwo (Arithmetic.Proofs.bilinear_rank_monotone _ _ 2 (by omega) hle.1)

theorem small_loop_ranks : Statements.SmallLoopRanks := by
  have hchar : ringChar ℝ ≠ 2 := by rw [ringChar.eq_zero]; norm_num
  refine ⟨?_, loop_rank_identity hchar 2 (by norm_num)⟩
  rw [loop_rank_identity hchar 1 le_rfl, complex_real_complexity]
  norm_num

end MachineProofs.LoopAlgebras.Proofs
