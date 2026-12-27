import CDComplexity.Walsh.Linear
import CDComplexity.WalshLower.Lower

/-! # The binary finite Fourier theorem in the circuit model of Section 2 -/

set_option autoImplicit false
namespace CDComplexity
universe u

/-- Theorem 2.5. The minimum is over joint circuits with arbitrary
coefficients, including gates that mix different input blocks.
Only the upper constant depends on the choice of ε. -/
theorem walsh_direct_sum :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (F : Type u) [Field F], (2 : F) ≠ 0 →
        ∀ n J : ℕ, 1 ≤ n → 1 ≤ J →
          c * J * 2^n * Real.sqrt n ≤ walshLinearCost F n J ∧
          (walshLinearCost F n J : ℝ) ≤ C * J * 2^n * (1+n:ℝ)^(1/2+ε) :=
  ⟨WalshLower.coefficient, WalshLower.coefficient_pos,
    walsh_direct_sum_of_fourier fourier_lower⟩

end CDComplexity
