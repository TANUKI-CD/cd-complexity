import CDComplexity.Walsh.Padding

/-! # Mean cost per output coordinate of the Walsh transform -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix
open scoped Kronecker

def average (n : ℕ) := (walshCost n : ℝ) / 2^n

variable {p s c k t r f : ℕ} {α : ℝ}

theorem average_nonneg (n : ℕ) : 0 ≤ average n := by unfold average;positivity

theorem average_le (n : ℕ) : average n ≤ n := by
  rw [average,div_le_iff₀ (by positivity)]
  exact_mod_cast walshCost_le n

theorem round (f : ℕ) : (unitCost f:ℝ) ≤ average f + 1 := by
  rw [unitCost,Nat.cast_add,Nat.cast_one,average]
  refine add_le_add_left ?_ _
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (walshCost f) (2^f)

theorem mean_pad (h : Run ((1 : Matrix (Fin p) (Fin p) Halves) ⊗ₖ H Halves (s*f))
    ((c*unitCost f + k)*2^(s*f))) (ht : 2^r ≤ t*p) :
    average (r+s*f) ≤ r + (t:ℝ) / 2^r * (c * unitCost f + k) := by
  rw [average,div_le_iff₀ (by positivity)]
  refine (Nat.cast_le.mpr (pad_step h ht)).trans_eq ?_
  push_cast
  rw [pow_add]
  field_simp

theorem amortize (hp : 0 < p) (ht : t*p ≤ 2*2^r)
    (hc : 4*(c:ℝ) ≤ (s:ℝ)^α*p) :
    (t:ℝ)/2^r ≤ 2 ∧ (t:ℝ)/2^r*c ≤ (s:ℝ)^α/2 := by
  have h : (t:ℝ)*p ≤ 2*2^r := by exact_mod_cast ht
  constructor
  · rw [div_le_iff₀ (by positivity)]
    exact (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ p by exact_mod_cast hp)).trans h
  · have h₁ := mul_le_mul_of_nonneg_left hc (show 0 ≤ (t:ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ (s:ℝ)^α by positivity)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith

theorem mean_step (hp : 0 < p) (hr : p ≤ 2^r)
    (hc : 4*(c:ℝ) ≤ (s:ℝ)^α*p)
    (h : Run ((1 : Matrix (Fin p) (Fin p) Halves) ⊗ₖ H Halves (s*f))
      ((c*unitCost f + k)*2^(s*f))) :
    average (r+s*f) ≤ (s:ℝ)^α/2 * average f + (r + 2*(c+k:ℝ)) := by
  obtain ⟨t,ht,hu⟩ := fill hp hr
  obtain ⟨ha,hb⟩ := amortize hp hu hc
  calc
    _ ≤ r + (t:ℝ)/2^r * (c*unitCost f+k) := mean_pad h ht
    _ ≤ r + (t:ℝ)/2^r * (c*(average f+1)+k) := by gcongr;exact round f
    _ = (t:ℝ)/2^r*c*average f + (r+(t:ℝ)/2^r*(c+k:ℝ)) := by ring
    _ ≤ _ := by have := average_nonneg f;gcongr

end CDComplexity.Walsh
