import CDComplexity.SmallPower.Threshold

/-!
# The cost of the mirror pairing for any positive exponent

At a halving cut the ratio of the growth factors is bounded by
(3/4)^α. For α > 0 this is strictly below one, so the weighted
cube estimate can be summed without a loss in the exponent.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
universe u

namespace SmallPower

variable {α B C : ℝ} {R : Type u} [CommRing R] [Nontrivial R] {m L n : ℕ}

private theorem shrink (hα : 0 < α) (hm : 4*(1+m) ≤ 3*(1+n)) :
    growth α m ≤ (3/4:ℝ)^α * growth α n := by
  have h : 4*(1+(m:ℝ)) ≤ 3*(1+(n:ℝ)) := by exact_mod_cast hm
  unfold growth
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hα.le

private theorem cost_step (hα : 0 < α) (hC : 0 ≤ C) (hB : C+9 ≤ B)
    (h : B * (3/4:ℝ)^α + C + 9 ≤ B)
    (hm : 4*(1+m) ≤ 3*(1+(m+L))) {c d : ℕ}
    (hc : (c:ℝ) ≤ C * 2^(m+L) * growth α L)
    (hd : (d:ℝ) ≤ B * 2^m * growth α m) :
    ((c+2^L*d+2*2^L+1:ℕ):ℝ) ≤ B * 2^(m+L) * growth α (m+L) := by
  have hb : 0 ≤ B := by linarith
  have ha := hα.le
  have hg := growth_one ha (m+L)
  have h₁ := hc.trans (mul_le_mul_of_nonneg_left
    (growth_mono ha (Nat.le_add_left L m)) (by positivity))
  have h₂ := hd.trans (mul_le_mul_of_nonneg_left (shrink hα hm) (by positivity))
  have h₃ : (2:ℝ)^L ≤ 2^(m+L) * growth α (m+L) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left L m)).trans
      (le_mul_of_one_le_right (by positivity) hg)
  have h₄ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L)).trans h₃
  push_cast
  have h₅ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (2:ℝ)^L)
  rw [pow_add] at h₁ h₃ h₄ ⊢
  have hu := mul_le_mul_of_nonneg_right h
    (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^m * 2^L) (growth_pos α (m+L)).le)
  linarith only [hu,h₁,h₃,h₄,h₅]

private theorem recurrence (hα : 0 < α) (hC : 0 ≤ C) (hB : C+9 ≤ B)
    (h : B * (3/4:ℝ)^α + C + 9 ≤ B) (hc : CubeArithBound.{u} α C)
    (h2 : IsUnit (2:R)) (n : ℕ) :
    ∃ c : ℕ, OmegaSteps R n c ∧ (c:ℝ) ≤ B * 2^n * growth α n := by
  have hb : 0 ≤ B := by linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · refine ⟨_,omega_direct R n,?_⟩
      have hg := growth_one (show 0 ≤ α by linarith) n
      push_cast
      calc
        _ ≤ B * (2:ℝ)^n := by
          rw [mul_comm ((2:ℝ)^n)]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (n:ℝ) < 2 := by exact_mod_cast hn
          linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hg
    · let L := n/2
      let m := n-L
      have hm : m < n := by unfold m L; omega
      obtain ⟨d,ho,hd⟩ := ih m hm
      obtain ⟨c,ht,hc'⟩ := hc R h2 L m (by unfold L; omega) (by unfold m L; omega)
      rw [show n = m+L by unfold m L; omega]
      exact ⟨_, arith_cut ht ho, cost_step hα hC hB h (by unfold m L; omega) hc' hd⟩

theorem rate (hα : 0 < α) (hC : 0 ≤ C) (hc : CubeArithBound.{u} α C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2:R) →
      ∀ n : ℕ, (omegaArith R n : ℝ) ≤ B * 2^n * growth α n := by
  let q := (3/4:ℝ)^α
  have hs : 0 < 1-q :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  have hq : 0 < q := by unfold q;positivity
  let B := (C+9)/(1-q)
  have hb : 0 < B := by unfold B; positivity
  have he : B * (1-q) = C+9 := div_mul_cancel₀ _ hs.ne'
  have hB : C+9 ≤ B := by nlinarith
  have he' : B*q+C+9 ≤ B := by linarith
  refine ⟨5*B,by positivity,?_⟩
  intro R _ _ h2 n
  obtain ⟨c,ho,hc'⟩ := recurrence hα hC hB he' hc h2 n
  have hu : (omegaArith R n : ℝ) ≤ 5*c := by exact_mod_cast ho.arith
  linarith only [hu,hc']

end SmallPower

/-- Uniform O(2^n (1+n)^α) mirror pairing for every α > 0. -/
theorem omega_arithmetic_pos {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2:R) →
      ∀ n : ℕ, (omegaArith R n : ℝ) ≤ B * 2^n * (1+n:ℝ)^α := by
  obtain ⟨_,hC,hc⟩ := cube_arithmetic_pos.{u} hα
  exact SmallPower.rate hα hC hc

end CDComplexity
