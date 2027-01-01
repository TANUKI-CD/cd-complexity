import CDComplexity.Endpoint.Theta
import Mathlib.Analysis.Asymptotics.Theta

/-! # The two Θ bounds expressed in terms of N = 2^n -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Asymptotics Filter

private theorem log_theta (f : ℕ → ℕ) {a b : ℝ} (ha : 0 < a)
    (h : ∀ n : ℕ, 3 ≤ n →
      a * ((2:ℝ)^n * Real.sqrt n) ≤ f n ∧
      (f n : ℝ) ≤ b * ((2:ℝ)^n * Real.sqrt n)) :
    (fun n => (f n : ℝ)) =Θ[atTop]
      (fun n : ℕ => let N := (2:ℝ)^n; N * Real.sqrt (Real.log N)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.sqrt (Real.log 2) := by positivity
  have e (n : ℕ) : (2:ℝ)^n * Real.sqrt (Real.log (2^n)) =
      Real.sqrt (Real.log 2) * (2^n * Real.sqrt n) := by
    rw [Real.log_pow, Real.sqrt_mul (by positivity)]
    ring
  constructor
  · refine isBigO_iff.mpr ⟨b / Real.sqrt (Real.log 2),?_⟩
    filter_upwards [eventually_ge_atTop 3] with n hn
    dsimp only
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      e,← mul_assoc,div_mul_cancel₀ _ hc.ne']
    exact (h n hn).2
  · refine isBigO_iff.mpr ⟨Real.sqrt (Real.log 2) / a,?_⟩
    filter_upwards [eventually_ge_atTop 3] with n hn
    dsimp only
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      e, div_mul_eq_mul_div, le_div_iff₀ ha, mul_assoc]
    rw [mul_comm _ a]
    exact mul_le_mul_of_nonneg_left (h n hn).1 hc.le

universe u

variable (R : Type u) [CommRing R] [Nontrivial R] [Algebra ℚ R]

theorem cd_isTheta :
    (fun n => (cdArith R n : ℝ)) =Θ[atTop]
      (fun n : ℕ => let N := (2:ℝ)^n; N * Real.sqrt (Real.log N)) := by
  obtain ⟨a,b,ha,_,h⟩ := arithmetic_theta_rational.{u}
  exact log_theta _ (b := b) ha fun n hn => ⟨(h R n hn).1,(h R n hn).2.1⟩

theorem loop_isTheta :
    (fun n => (loopArith R n : ℝ)) =Θ[atTop]
      (fun n : ℕ => let N := (2:ℝ)^n; N * Real.sqrt (Real.log N)) := by
  obtain ⟨a,b,ha,_,h⟩ := arithmetic_theta_rational.{u}
  exact log_theta _ (b := b) ha fun n hn => (h R n hn).2.2

end CDComplexity
