import CDComplexity.Consequences.Exponent

/-!
# The linear transformations dominate the rank bound

The estimate on the number of products is of smaller order than the
total arithmetic cost. The proof uses only the lower Fourier estimate.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Filter Topology Asymptotics OpenTanuki
universe u

theorem pow_le_tower (j : ℕ) : 2^j ≤ tower j := by
  cases j with
  | zero => exact le_rfl
  | succ k => rw [tower];exact Nat.pow_le_pow_right (by decide) (tower_above _)

theorem logStar_pow (n : ℕ) (hn : 1 ≤ n) : 2^logStar n ≤ 2*n := by
  cases h : logStar n with
  | zero => simp only [pow_zero];omega
  | succ k =>
    have h' : tower k < n := by
      by_contra! he
      have := (logStar_iff n k).mpr he
      omega
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ ((pow_le_tower _).trans h'.le)

theorem logStar_le_log (n : ℕ) (hn : 1 ≤ n) :
    1 + (logStar n:ℝ) ≤ 2 + Real.log n / Real.log 2 := by
  have h : (2:ℝ)^logStar n ≤ 2*n := by exact_mod_cast logStar_pow n hn
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at hl
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  linarith

theorem logStar_small :
    Tendsto (fun n : ℕ => (1 + (logStar n:ℝ)) / Real.sqrt n) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (h₂.const_div_atTop 2).add (h₁.div_const (Real.log 2))
  rw [zero_div,zero_add] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply le_trans (div_le_div_of_nonneg_right (logStar_le_log n hn) (Real.sqrt_nonneg _))
  exact le_of_eq (by ring)

variable {c : ℝ} {B : ℕ} {f g : ℕ → ℕ}

/-- At the order of the rank bound, the product gates consume a vanishing
fraction of any circuit satisfying the arithmetic lower bound. -/
theorem rank_cost_separation (hf : ArithmeticLower f c) (hc : 0 < c)
    (hg : ∀ n, g n ≤ B * (1+logStar n)*2^n) :
    (fun n => (g n:ℝ)) =o[atTop] (fun n => (f n:ℝ)) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact fun he => False.elim ((hf.pos hc hn).ne' he)
  · have h := logStar_small.const_mul (B/c)
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
    filter_upwards [eventually_ge_atTop 3] with n hn
    have h₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h₁ : (g n:ℝ) ≤ B*(1+(logStar n:ℝ))*2^n := by exact_mod_cast hg n
    apply le_trans (div_le_div₀ (by positivity) h₁ (by positivity) (hf n hn))
    exact le_of_eq (by field_simp)

theorem linear_cost_required (hf : ArithmeticLower f c) (hc : 0 < c)
    (hg : ∀ n, g n ≤ B * (1+logStar n)*2^n)
    {l : ℕ → ℕ} (hl : ∀ n, f n ≤ g n + l n) :
    ∀ᶠ n : ℕ in atTop, c/2 * 2^n * Real.sqrt n ≤ l n := by
  have hs := (rank_cost_separation hf hc hg).def (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [hs,eventually_ge_atTop 3] with n hs hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)] at hs
  have he : (f n:ℝ) ≤ g n + (l n:ℝ) := by exact_mod_cast hl n
  linarith [hf n hn]

variable {R : Type u} [CommRing R] [Nontrivial R]

variable {a : ℝ}

theorem cd_rank_small_of_walsh (hw : WalshLowerAt.{u} 1 a) (ha : 0 < a) (h2 : IsUnit (2:R)) :
    (fun n => (cdRank R n:ℝ)) =o[atTop] (fun n => (cdArith R n:ℝ)) := by
  obtain ⟨B,h⟩ := theoremC.{u}
  exact rank_cost_separation (B := B) (fun _ hn => cd_arith_lower_of_walsh hw ha h2 hn) (transferConstant_pos ha)
    (fun n => (h R h2 n).2)

theorem loop_rank_small_of_walsh (hw : WalshLowerAt.{u} 1 a) (ha : 0 < a) (h2 : IsUnit (2:R)) :
    (fun n => (tensorRank (loopTensor R n):ℝ)) =o[atTop] (fun n => (loopArith R n:ℝ)) := by
  obtain ⟨B,h⟩ := loop_rank_bound.{u}
  exact rank_cost_separation (B := B) (fun _ hn => loop_arith_lower_of_walsh hw ha h2 hn) (transferConstant_pos ha)
    (h R h2)

end CDComplexity
