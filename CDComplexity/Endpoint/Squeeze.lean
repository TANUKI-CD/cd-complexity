import CDComplexity.Arithmetic.Lower
import CDComplexity.Endpoint.Bounds

/-! # Uniform comparison with 2^n √n for both products -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint

universe u

theorem growth_le (n : ℕ) (hn : 3 ≤ n) :
    growth (1/2) n ≤ 2 * Real.sqrt n := by
  unfold growth
  rw [← Real.sqrt_eq_rpow]
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The two actual minimal costs have the same lower and upper constants. -/
theorem squeeze {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ} {B : ℝ}
    (h2 : IsUnit (2:R)) (hn : 3 ≤ n) (hB : 0 < B)
    (hc : (cdArith R n : ℝ) ≤ B * 2^n * growth (1/2) n)
    (hl : (loopArith R n : ℝ) ≤ B * 2^n * growth (1/2) n) :
    let s := (2:ℝ)^n * Real.sqrt n
    lowerConstant * s ≤ cdArith R n ∧ (cdArith R n : ℝ) ≤ 2*B*s ∧
    lowerConstant * s ≤ loopArith R n ∧ (loopArith R n : ℝ) ≤ 2*B*s := by
  have h := mul_le_mul_of_nonneg_left (growth_le n hn) (by positivity : 0 ≤ B * 2^n)
  dsimp only
  have h₁ := cd_arith_lower h2 hn
  have h₂ := loop_arith_lower h2 hn
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end CDComplexity.Endpoint
