import CDComplexity.SmallPower.Threshold
import CDComplexity.CubeArithmetic

/-! # The smaller exponents for an arbitrary number of copies -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
universe u

/-- A weight, and both data arrays, may be arbitrary elements of the
input algebra. The constant is uniform in the index type of the copies. -/
theorem cube_arithmetic_all_pos {α : ℝ} (hα : 0 < α) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2:R) →
      ∀ (L : ℕ) (I : Type) [Fintype I], 1 ≤ L → 2^L ≤ Fintype.card I →
        ∃ c : ℕ, CubeCircuit R L I c ∧
          (c:ℝ) ≤ D * 2^L * Fintype.card I * (1+L:ℝ)^α := by
  obtain ⟨C,hC,h⟩ := cube_arithmetic_pos.{u} hα
  refine ⟨2*C+1,by positivity,?_⟩
  intro R _ _ h2 L I _ hL hI
  let K := Fintype.card I
  let m := Nat.clog 2 K
  have hk : K ≤ 2^m := Nat.le_pow_clog (by decide) _
  have hm : L ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hI.trans hk)
  have hk' : 2^m ≤ 2*K := by
    have hK : 1 < K := lt_of_lt_of_le (Nat.one_lt_pow (by omega) (by decide)) hI
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) hK
    rw [show m = m-1+1 by omega,pow_succ']
    exact Nat.mul_le_mul_left 2 hp.le
  obtain ⟨c,hc,hb⟩ := h R h2 L m hL hm
  refine ⟨c,hc.pad hk,hb.trans (mul_le_mul_of_nonneg_right ?_ (growth_pos _ _).le)⟩
  have hkr : (2:ℝ)^m ≤ 2*K := by exact_mod_cast hk'
  rw [pow_add]
  calc
    _ ≤ C * (2*K * 2^L) := by gcongr
    _ = 2*C * 2^L * K := by ring
    _ ≤ _ := by unfold K;gcongr;linarith

end CDComplexity
