import CDComplexity.Endpoint.FromCircuit
import Alman.Sharp.HSharpWalsh

/-!
# The endpoint upper bound with rational scalars

Alman's theorem on the cost of one Walsh transform uses rational
coefficients. The same two constants suffice over all nontrivial
commutative algebras over ℚ.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
universe u

theorem walsh_rational :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (R : Type u) [CommRing R] [Algebra ℚ R], Endpoint.SharpWalsh R H := by
  obtain ⟨A,e,_,h⟩ := Sharp.hsquare_root
  exact ⟨3*A+1, by positivity,fun R _ _ =>
    Endpoint.from_circuit (algebraMap ℚ R) (t := fun n => Sharp.tower e (n+2)) h⟩

theorem theoremB_rational :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : Type u) [CommRing R] [Nontrivial R] [Algebra ℚ R],
      ∀ n : ℕ, let b := B * 2^n * (1+n:ℝ)^(1/2:ℝ)
        omegaArith R n ≤ b ∧ cdArith R n ≤ b ∧ loopArith R n ≤ b := by
  obtain ⟨C,hC,hc⟩ := cube_arithmetic_pos.{u} (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨H,hH,hf⟩ := walsh_rational.{u}
  exact ⟨4000*(C+H+4), by positivity, fun R _ _ _ n =>
    Endpoint.arithmetic_bounds hC hH hc (hf R) (Endpoint.two_unit (algebraMap ℚ R)) n⟩

end CDComplexity
