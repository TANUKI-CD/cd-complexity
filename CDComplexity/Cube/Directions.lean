import CDComplexity.Cube.Words

/-!
# A family of signed directions

Independently choose k rows of signs. For each nonzero c the exponential
test has mean at most exp(-k/16) and is at least one if the lower bound
fails. A finite sum over the short words makes the estimate simultaneous.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Finset Real
open scoped BigOperators

variable {I : Type} [Fintype I] {t k n : ℕ}

abbrev Rows (I : Type) (k : ℕ) := Fin k → I → Bool

def directions (σ : Rows I k) (i : I) : Point k := fun j => sign (σ j i)

omit [Fintype I] in
theorem directions_energy (σ : Rows I k) (i : I) :
    energy (directions σ i) = k := by simp [energy,directions]

theorem directions_eval (σ : Rows I k) (c : I → ℤ) (j : Fin k) :
    (combine (directions σ) c j : ℝ) = signed (fun i => (c i:ℝ)) univ (σ j) := by
  simp [combine,Finset.sum_apply,directions,signed,mul_comm]

def weight (c : I → ℤ) (σ : Rows I k) : ℝ :=
  if c = 0 then 0 else
    Real.exp ((k:ℝ)/600 - energy (combine (directions σ) c) / (6*(energy c:ℝ)))

theorem weight_nonneg (c : I → ℤ) (σ : Rows I k) : 0 ≤ weight c σ := by
  unfold weight
  split <;> positivity

theorem weight_detect {c : I → ℤ} {σ : Rows I k}
    (h : 100 * energy (combine (directions σ) c) < k * energy c) :
    1 ≤ weight c σ := by
  have hc : c ≠ 0 := by rintro rfl; simp at h
  have hp : 0 < (energy c:ℝ) := by exact_mod_cast energy_pos hc
  have h' : 100 * (energy (combine (directions σ) c):ℝ) < k * (energy c:ℝ) := by
    exact_mod_cast h
  rw [weight,ite_eq_right hc,Real.one_le_exp_iff,sub_nonneg,div_le_iff₀ (by positivity)]
  linarith

variable [DecidableEq I]

theorem mean_weight (c : I → ℤ) :
    (𝔼 σ : Rows I k, weight c σ) ≤ Real.exp (-(k:ℝ)/16) := by
  by_cases hc : c = 0
  · simp only [weight,ite_eq_left hc,expect_const_zero]
    positivity
  have hp : 0 < (energy c:ℝ) := by exact_mod_cast energy_pos hc
  let f (x : I → Bool) := Real.exp (-(signed (fun i => (c i:ℝ)) univ x ^ 2 /
    (6*(energy c:ℝ))))
  have hf : (𝔼 x, f x) ≤ Real.exp (-(1/12)) :=
    signed_exp _ (by simp [energy]) hp
  have hw (σ : Rows I k) : weight c σ = Real.exp ((k:ℝ)/600) * ∏ j, f (σ j) := by
    rw [weight,ite_eq_right hc,sub_eq_add_neg,Real.exp_add]
    congr 1
    unfold f
    rw [← Real.exp_sum]
    congr 1
    simp only [energy,Int.cast_sum,Int.cast_pow,Finset.sum_div,
      Finset.sum_neg_distrib,directions_eval]
  simp only [hw,←mul_expect,mean_product (fun _ : Fin k => f),prod_const,
    card_univ,Fintype.card_fin]
  calc
    _ ≤ Real.exp ((k:ℝ)/600) * Real.exp (-(1/12)) ^ k := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact pow_le_pow_left₀ (expect_nonneg (fun _ _ => (exp_pos _).le)) hf _
    _ ≤ _ := by
      rw [←Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) k]

omit [DecidableEq I] in
theorem directions_exist (hi : Fintype.card I ≤ 2^t) (hk : 16*((t+2)*n) < k) :
    ∃ σ : Rows I k, ∀ c : I → ℤ, mass c ≤ n →
      k * energy c ≤ 100 * energy (combine (directions σ) c) := by
  classical
  let s := words I n
  let f := fun σ : Rows I k => ∑ c ∈ s, weight c σ
  have hm : (𝔼 σ, f σ) < 1 := by
    unfold f
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _c ∈ s, Real.exp (-(k:ℝ)/16) := sum_le_sum fun c _ => mean_weight c
      _ = (s.card:ℝ) * Real.exp (-(k:ℝ)/16) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ Real.exp (((t+2)*n:ℕ):ℝ) * Real.exp (-(k:ℝ)/16) := by
        exact mul_le_mul_of_nonneg_right
          ((show (s.card:ℝ) ≤ (2:ℝ)^((t+2)*n) by exact_mod_cast words_card hi n).trans
            (two_pow_le_exp _)) (exp_pos _).le
      _ < _ := by
        rw [← Real.exp_add,Real.exp_lt_one_iff]
        have h' : 16*(((t+2)*n:ℕ):ℝ) < k := by exact_mod_cast hk
        linarith
  obtain ⟨σ,hσ⟩ := exists_small_mean f hm
  refine ⟨σ,fun c hc => le_of_not_gt fun h => hσ.not_ge ?_⟩
  exact (weight_detect h).trans (single_le_sum (f := fun d => weight d σ)
    (fun _ _ => weight_nonneg ..) (words_mem n hc))

end CDComplexity.Cube
