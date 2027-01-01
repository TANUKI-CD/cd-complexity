import CDComplexity.Endpoint.WalshCost
import CDComplexity.Arithmetic.Lower
import CDComplexity.SmallPower.Mirror
import CDComplexity.Consequences.Exponent

/-!
# The Walsh cost controls both products over the full class of rings

The mirror term is smaller than every positive fraction of the
transform cost for all sufficiently large levels, uniformly in R.
This gives multiplicative comparisons with the transform at the
same level, even when the sharp Walsh bound is unavailable.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Filter Endpoint

universe u
variable {ε B c : ℝ}

private theorem absorb (hε : 0 < ε) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (93+ε) * (90*B+910) * 2^n * growth (1/4) n ≤
      ε * (c * 2^n * Real.sqrt n) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  let k := (93+ε) * (90*B+910)
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (k * (2:ℝ)^((1:ℝ)/4) / (ε*c)))] with n hn hs
  have ha := (div_le_iff₀ (by positivity : 0 < ε*c)).mp hs
  have hb := mul_le_mul_of_nonneg_left (CDComplexity.growth_le hn (by norm_num : (0:ℝ) ≤ 1/4))
    (by unfold k; positivity : 0 ≤ k * 2^n)
  have he : Real.sqrt n = (n:ℝ)^((1:ℝ)/4) * (n:ℝ)^((1:ℝ)/4) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add (by positivity)]
    norm_num
  refine hb.trans ?_
  rw [he]
  have hd := mul_le_mul_of_nonneg_right ha
    (by positivity : 0 ≤ (2:ℝ)^n * (n:ℝ)^((1:ℝ)/4))
  linarith only [hd]

private theorem compare_mul {e d w x : ℝ} (hε : 0 < ε) (he : 0 ≤ e)
    (hd : 7*d ≤ e) (h : (93+ε)*e ≤ ε*x) (hw : w ≤ 4*x+7*d)
    {a : ℝ} (ha : a ≤ 93) (h₁ : 0 ≤ w) (h₂ : x ≤ a*w+e) :
    w ≤ (4+ε)*x ∧ x ≤ (a+ε)*w ∧ e ≤ ε*w := by
  have h₃ := mul_le_mul_of_nonneg_right ha h₁
  have h₄ := mul_le_mul_of_nonneg_left (h₂.trans (add_le_add_left h₃ e)) hε.le
  have h₅ : e ≤ ε*w := by linarith
  refine ⟨?_,by linarith only [h₂,h₅],h₅⟩
  linarith [mul_nonneg hε.le he]

variable {R : Type u} [CommRing R]

private theorem compare_level (hε : 0 < ε)
    (h2 : IsUnit (2:R)) {n : ℕ} (hn : 3 ≤ n)
    (hu : (omegaArith R n:ℝ) ≤ B*2^n*growth (1/4) n)
    (ha : (93+ε) * (90*B+910) * 2^n * growth (1/4) n ≤ ε * (c * 2^n * Real.sqrt n))
    (hc : c * 2^n * Real.sqrt n ≤ cdArith R n)
    (hl : c * 2^n * Real.sqrt n ≤ loopArith R n) :
    let w := (walshArith R n:ℝ)
    w ≤ (4+ε)*cdArith R n ∧ (cdArith R n:ℝ) ≤ (90+ε)*w ∧
    w ≤ (4+ε)*loopArith R n ∧ (loopArith R n:ℝ) ≤ (93+ε)*w ∧
    (omegaArith R n:ℝ) ≤ ε*w := by
  let e := 90*(omegaArith R n:ℝ)+910*2^n
  have hg := mul_le_mul_of_nonneg_left (growth_one (by norm_num : (0:ℝ) ≤ 1/4) n)
    (by positivity : 0 ≤ (2:ℝ)^n)
  have he : e ≤ (90*B+910)*2^n*growth (1/4) n := by unfold e; linarith only [hu,hg]
  have h := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 93+ε)
  rw [← mul_assoc,← mul_assoc] at h
  have hd : 7*(2:ℝ)^n ≤ e := by
    unfold e
    linarith [Nat.cast_nonneg (α := ℝ) (omegaArith R n),pow_pos (by norm_num : (0:ℝ) < 2) n]
  have hw := walshArith_le_iff.mp (le_refl (walshArith R n))
  have hw' : (0:ℝ) ≤ walshArith R n := by positivity
  have h₁ : (cdArith R n:ℝ) ≤
      90*omegaArith R n+90*walshArith R n+900*2^n := by
    exact_mod_cast Endpoint.arith_forward h2 hw
  have h₂ : (loopArith R n:ℝ) ≤ cdArith R n+3*walshArith R n+10*2^n := by
    exact_mod_cast Endpoint.loop_arith_upper h2 hw
  obtain ⟨hwc,hwl⟩ := two_stages h2 (show 2 ≤ n by omega)
  have hen : 0 ≤ e := by unfold e; positivity
  obtain ⟨wc,cw,ew⟩ := compare_mul hε hen hd
    ((h.trans ha).trans (mul_le_mul_of_nonneg_left hc hε.le))
    (by exact_mod_cast hwc : (walshArith R n:ℝ) ≤ 4*cdArith R n+7*2^n)
    (by norm_num : (90:ℝ) ≤ 93) hw' (by unfold e; linarith [pow_pos (by norm_num : (0:ℝ) < 2) n])
  obtain ⟨wl,lw,_⟩ := compare_mul hε hen hd
    ((h.trans ha).trans (mul_le_mul_of_nonneg_left hl hε.le))
    (by exact_mod_cast hwl : (walshArith R n:ℝ) ≤ 4*loopArith R n+7*2^n)
    le_rfl hw' (by unfold e; linarith only [h₁,h₂])
  exact ⟨wc,cw,wl,lw,le_trans (by
    unfold e
    linarith [Nat.cast_nonneg (α := ℝ) (omegaArith R n),pow_pos (by norm_num : (0:ℝ) < 2) n]) ew⟩

/-- Pointwise comparisons at the same dimension, with a threshold
independent of the coefficient ring. -/
theorem arithmetic_vs_walsh (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2:R) →
      let w := (walshArith R n:ℝ)
      w ≤ (4+ε)*cdArith R n ∧ (cdArith R n:ℝ) ≤ (90+ε)*w ∧
      w ≤ (4+ε)*loopArith R n ∧ (loopArith R n:ℝ) ≤ (93+ε)*w ∧
      (omegaArith R n:ℝ) ≤ ε*w := by
  obtain ⟨B,hB,hu⟩ := omega_arithmetic_pos.{u} (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop 3,absorb hε hB lowerConstant_pos] with n hn ha
  intro R _ _ h2
  exact compare_level hε h2 hn (hu R h2 n) ha (cd_arith_lower h2 hn) (loop_arith_lower h2 hn)

end CDComplexity
