import CDComplexity.Endpoint.Rational
import CDComplexity.Endpoint.Squeeze

/-! # Matching bounds for the arithmetic complexities over ℚ-algebras -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
universe u

/-- For N = 2^n both costs are Θ(N √(log N)), with the same absolute
constants for every nontrivial commutative ℚ-algebra. -/
theorem arithmetic_theta_rational :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (R : Type u) [CommRing R] [Nontrivial R] [Algebra ℚ R], ∀ n : ℕ, 3 ≤ n →
        let s := (2:ℝ)^n * Real.sqrt n
        a*s ≤ cdArith R n ∧ (cdArith R n : ℝ) ≤ b*s ∧
        a*s ≤ loopArith R n ∧ (loopArith R n : ℝ) ≤ b*s := by
  obtain ⟨B,hB,h⟩ := theoremB_rational.{u}
  refine ⟨lowerConstant,2*B,lowerConstant_pos,by positivity,?_⟩
  intro R _ _ _ n hn
  obtain ⟨_,hc,hl⟩ := h R n
  exact Endpoint.squeeze (Endpoint.two_unit (algebraMap ℚ R)) hn hB hc hl

end CDComplexity
