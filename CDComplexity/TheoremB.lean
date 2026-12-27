import CDComplexity.Local.Growth
import CDComplexity.Walsh.Upper

/-!
# Theorem B

The weighted-cube estimate of Proposition 5.4 follows from the same
Fourier upper bound as the rest of the algorithm. Walsh.Upper
proves that bound over the dyadic rationals.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
universe u

namespace Local

theorem parameters {δ : ℝ} (hδ : 0 < δ) :
    ∃ a e : ℕ, a*a = 4*e ∧ a+1 ≤ e ∧ ((6*a:ℕ):ℝ) ≤ ((a*a:ℕ):ℝ)*δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (6/δ)
  rw [div_lt_iff₀ hδ] at hk
  let a := 4*(k+2)
  refine ⟨a,4*(k+2)^2,by unfold a;ring,by unfold a;nlinarith,?_⟩
  have h : 6 ≤ (a:ℝ) * δ := by
    unfold a
    push_cast
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) a)]

theorem direct_le {N L : ℕ} (h : L ≤ N) {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    ((2^L*(L*(2^m*2+2)+1):ℕ):ℝ) ≤ (4*N+1:ℝ) * 2^(m+L) * growth α L := by
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (growth_one hα L))
  suffices 2^L*(L*(2^m*2+2)+1) ≤ (4*N+1)*2^(m+L) by exact_mod_cast this
  rw [pow_add,mul_comm (2^L),←mul_assoc]
  apply Nat.mul_le_mul_right
  have he : 1 ≤ 2^m := Nat.one_le_pow _ _ (by decide)
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ h) he)
  nlinarith [Nat.mul_le_mul_left N he]

theorem cube_estimate {β δ H : ℝ} (hβ : 1/2 ≤ β) (hδ : 0 < δ)
    (hH : 0 ≤ H) (hf : FourierUpperBound β H) :
    ∃ C : ℝ, 0 ≤ C ∧ CubeArithBound.{u} (β+δ) C := by
  obtain ⟨a,e,ha,he,hw⟩ := parameters hδ
  let D := 4*(cutoff a e:ℝ)+1
  refine ⟨max D (costBound a β δ H),le_max_of_le_left (by unfold D;positivity),?_⟩
  intro R _ _ h2 L m hL hm
  rcases le_or_gt L (cutoff a e) with hs | hs
  · refine ⟨_,cube_direct R L m,(direct_le hs (show 0 ≤ β+δ by linarith) m).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left ..) (by positivity)) (growth_pos ..).le
  · obtain ⟨z,ρ,hz,hb,ht⟩ := large_plan ha he hs
    have hm' : 2^L ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
    refine ⟨_,ρ.cube_steps h2 (hb.trans hm') (ht.trans hm'),
      (cost_le ρ hz ha rfl hβ hδ.le hH hw hf m).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right ..) (by positivity)) (growth_pos ..).le

end Local

/-- Proposition 5.4 for the copy counts used in the tree recurrence. -/
theorem cube_arithmetic : CubeArithmetic.{u} := by
  intro α hα
  let β := (α+1/2)/2
  have hβ : 1/2 < β := by unfold β;linarith
  obtain ⟨H,hH,hf⟩ := fourier_upper β hβ
  have h := Local.cube_estimate.{u} hβ.le (show 0 < α-β by unfold β;linarith) hH hf
  rwa [show β+(α-β) = α by ring] at h

/-- Theorem B and the arithmetic upper bound for the loop product.
One constant works for every admissible coefficient ring. -/
theorem theoremB {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2:R) →
      ∀ n : ℕ, let b := B * 2^n * (1+n:ℝ)^(1/2+ε)
        omegaArith R n ≤ b ∧ cdArith R n ≤ b ∧ loopArith R n ≤ b :=
  theoremB_of_cube fourier_upper cube_arithmetic hε

end CDComplexity
