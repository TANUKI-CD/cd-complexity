import CDComplexity.Endpoint.Bounds
import CDComplexity.Endpoint.Walsh

/-! # The cost of a rational Walsh circuit after compilation -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint

universe u
variable {R : Type u} [CommRing R]

theorem sqrt_le_growth (n : ℕ) : (n.sqrt : ℝ) ≤ growth (1/2) n := by
  unfold growth
  rw [← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  have h : (n.sqrt : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  linarith

theorem from_circuit (f : ℚ →+* R) {A : ℕ} {t : ℕ → ℕ}
    (h : ∀ n : ℕ, Sharp.HCircuit (Sharp.walsh n) (2^n * n.sqrt * A) (t n)) :
    SharpWalsh R (3*A+1) := by
  intro n
  have hw := run_walsh (h n)
  refine ⟨_,fun _ _ _ => substitute f hw,?_⟩
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (sqrt_le_growth n)
    (by positivity : (0:ℝ) ≤ (2:ℝ)^n * A)
  have h₂ := mul_le_mul_of_nonneg_left (growth_one (by norm_num : (0:ℝ) ≤ 1/2) n)
    (by positivity : (0:ℝ) ≤ (2:ℝ)^n)
  linarith

end CDComplexity.Endpoint
