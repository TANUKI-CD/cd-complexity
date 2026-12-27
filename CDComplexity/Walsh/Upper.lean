import CDComplexity.Walsh.Average
import CDComplexity.Walsh.Parameters
import CDComplexity.ArithmeticRecurrence

/-!
# The binary Walsh upper bound

This proves the upper-bound input used by Section 2 of the manuscript.
The algorithm uses dyadic coefficients. One finite circuit template
is chosen for each exponent, then used recursively at every length.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity

namespace Walsh
variable {s p c f r : ℕ} {α C : ℝ}

theorem growth_step (hα : 0 ≤ α) (hs : s ≤ r) :
    (s:ℝ)^α * growth α f ≤ growth α (r+s*f) := by
  rw [growth,growth,←Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hα
  have h : (s:ℝ) ≤ r := by exact_mod_cast hs
  push_cast;linarith

theorem contract (hα : 0 ≤ α) (hs : s ≤ r) (hC : 0 ≤ C)
    (hf : average f ≤ C * growth α f) :
    (s:ℝ)^α/2 * average f + C/2 ≤ C * growth α (r+s*f) := by
  have h₁ := mul_le_mul_of_nonneg_left hf (show 0 ≤ (s:ℝ)^α/2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (growth_step (f := f) hα hs) hC
  have h₃ := mul_le_mul_of_nonneg_left (growth_one hα (r+s*f)) hC
  linarith

theorem solve (hα : 0 ≤ α) (hs : 2 ≤ s) (hp : 0 < p)
    (hb : Batch Halves s p c) (hc : 4*(c:ℝ) ≤ (s:ℝ)^α*p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, average n ≤ C * growth α n := by
  obtain ⟨k,hk⟩ := hb
  let C : ℝ := 2*(2*s+p+2*(c+k:ℝ))
  have hC : 0 ≤ C := by unfold C;positivity
  refine ⟨C,hC,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < s+p
    · have hn : (n:ℝ) < s+p := by exact_mod_cast h
      have hn' : (n:ℝ) ≤ C := by
        unfold C
        linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) c,
          Nat.cast_nonneg (α := ℝ) s,Nat.cast_nonneg (α := ℝ) p]
      exact (average_le n).trans (hn'.trans (le_mul_of_one_le_right hC (growth_one hα _)))
    obtain ⟨r,f,rfl,hf,hr,hrp,hr'⟩ := pad_inputs hs (le_of_not_gt h)
    have hr₀ : (r:ℝ) ≤ 2*s+p := by exact_mod_cast hr'
    exact (mean_step hp hrp hc (hk f)).trans
      ((add_le_add_right (show (r:ℝ)+2*(c+k:ℝ) ≤ C/2 by unfold C;linarith) _).trans
        (contract hα hr hC (ih f hf)))

end Walsh

/-- The fixed binary radix case needed by Theorem B. -/
theorem fourier_upper : FourierUpper := by
  intro α hα
  obtain ⟨s,p,c,hs,hp,hb,hc⟩ := Walsh.Parameters.batch hα
  obtain ⟨C,hC,h⟩ := Walsh.solve (by linarith) hs hp hb hc
  refine ⟨C,hC,fun n => ?_⟩
  have he := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp (h n)
  rw [mul_right_comm]
  exact he

end CDComplexity
