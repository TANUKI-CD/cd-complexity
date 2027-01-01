import CDComplexity.Endpoint.Reduction
import CDComplexity.SmallPower.Threshold

/-! # Sharp multiplication bounds from a Walsh circuit over R -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint

universe u
variable {C H : ℝ} {R : Type u} [CommRing R] [Nontrivial R]

def SharpWalsh (R : Type u) [CommRing R] (H : ℝ) : Prop :=
  ∀ n : ℕ, ∃ d : ℕ, WalshAt R n d ∧ (d:ℝ) ≤ H * 2^n * growth (1/2) n

theorem arithmetic_bounds_at {d n : ℕ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hc : CubeArithBound.{u} (1/2) C)
    (ht : WalshAt R n d) (hw : (d:ℝ) ≤ H * 2^n * growth (1/2) n) (h2 : IsUnit (2:R)) :
    let b := (4000*(C+H+4)) * 2^n * growth (1/2) n
    omegaArith R n ≤ b ∧ cdArith R n ≤ b ∧ loopArith R n ≤ b := by
  obtain ⟨c,ho,hc'⟩ := omega_recurrence le_rfl hC hc h2 n
  have h₁ : (omegaArith R n : ℝ) ≤ 5*c := by exact_mod_cast ho.arith
  have h₂ : (cdArith R n : ℝ) ≤ 90*omegaArith R n + 90*d + 900*(2:ℝ)^n := by
    exact_mod_cast arith_forward h2 ht
  have h₃ : (loopArith R n : ℝ) ≤ cdArith R n + 3*d + 10*(2:ℝ)^n := by
    exact_mod_cast loop_arith_upper h2 ht
  have hg := growth_one (show 0 ≤ (1/2) by linarith) n
  have hn := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (2:ℝ)^n)
  have h0 : 0 ≤ C * (2:ℝ)^n * growth (1/2) n := by positivity
  have h0' : 0 ≤ H * (2:ℝ)^n * growth (1/2) n := by positivity
  have hn0 : 0 ≤ (2:ℝ)^n := by positivity
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- A single constant for the mirror tensor, multiplication and the
loop product. These are the actual minimal total costs. -/
theorem arithmetic_bounds (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hc : CubeArithBound.{u} (1/2) C) (hf : SharpWalsh R H)
    (h2 : IsUnit (2:R)) (n : ℕ) :
    let b := (4000*(C+H+4)) * 2^n * growth (1/2) n
    omegaArith R n ≤ b ∧ cdArith R n ≤ b ∧ loopArith R n ≤ b := by
  obtain ⟨d,ht,hw⟩ := hf n
  exact arithmetic_bounds_at hC hH hc ht hw h2

end CDComplexity.Endpoint
