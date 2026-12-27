import CDComplexity.Walsh.Predictor
import CDComplexity.Cube.Moments

/-!
# Concentration of the binary shifts

We take m = n² and allow a window of width 2nz+1. At every
frequency only an exponentially small fraction of shifts lie outside
it. The calculation uses finite uniform averages of signed sums.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open MachineProofs.LoopAlgebras Finset Real
open scoped BigOperators

variable {m n z b : ℕ}

def lower (n z : ℕ) := n^2/2 - z*n

def exceptional (n z b : ℕ) : Finset (Index (n^2)) :=
  univ.filter fun k => count k < lower n z ∨ lower n z + b < count k

def imbalance (k : Index m) : ℝ := m - 2*(count k:ℝ)

theorem imbalance_eq (k : Index m) : imbalance k = ∑ i, bitSign ℝ (k i) := by
  have ha (i : Fin m) : bitSign ℝ (k i) = 1 - 2*(if k i then (1:ℝ) else 0) := by
    cases k i <;> norm_num [bitSign]
  simp only [ha,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,sum_boole,imbalance,count,ones]

theorem imbalance_mean (r : ℝ) (m : ℕ) :
    (𝔼 k : Index m, exp (r * imbalance k)) ≤ exp (m * (r^2/2)) := by
  let f (i : Fin m) (b : Bool) := exp (r * bitSign ℝ b)
  have h (k : Index m) : exp (r * imbalance k) = ∏ i, f i (k i) := by
    rw [imbalance_eq,mul_sum,Real.exp_sum]
  have he (i : Fin m) : (𝔼 b, f i b) = Real.cosh r := by
    simp [expect_eq_sum_div_card,Real.cosh_eq,f,bitSign,add_comm]
  simp only [h,Index,Cube.mean_product f,he,prod_const,card_univ,Fintype.card_fin]
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _

theorem exceptional_large (hb : 2*z*n+1 ≤ b) {k : Index (n^2)} (hk : k ∈ exceptional n z b) :
    2*(z:ℝ)*n ≤ imbalance k ∨ 2*(z:ℝ)*n ≤ -imbalance k := by
  obtain h | h := (mem_filter.mp hk).2
  · left
    rw [imbalance,le_sub_iff_add_le]
    unfold lower at h
    exact_mod_cast (show 2*z*n+2*count k ≤ n^2 by rw [mul_assoc];omega)
  · right
    rw [imbalance,neg_sub,le_sub_iff_add_le]
    unfold lower at h
    rw [mul_assoc] at hb
    exact_mod_cast (show 2*z*n+n^2 ≤ 2*count k by rw [mul_assoc];omega)

theorem exceptional_card (hn : 0 < n) (hb : 2*z*n+1 ≤ b) :
    (exceptional n z b).card * 2^(z^2) ≤ 2 * 2^(n^2) := by
  let r := (z:ℝ)/n
  let f (k : Index (n^2)) := exp (r * imbalance k) + exp (-r * imbalance k)
  have hmean : (𝔼 k, f k) ≤ 2 * exp ((z:ℝ)^2/2) := by
    unfold f
    rw [expect_add_distrib,two_mul]
    refine (add_le_add (imbalance_mean r _) (imbalance_mean (-r) _)).trans_eq ?_
    rw [neg_sq,Nat.cast_pow]
    have he : (n:ℝ)^2 * (r^2/2) = z^2/2 := by unfold r;field_simp
    rw [he]
  have hpos : 0 ≤ r := by unfold r;positivity
  have hlarge (k : Index (n^2)) (hk : k ∈ exceptional n z b) :
      exp (2*(z:ℝ)^2) ≤ f k := by
    have he : 2*(z:ℝ)^2 = r*(2*z*n) := by unfold r;field_simp
    rw [he]
    rcases exceptional_large hb hk with h | h
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hpos)).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    · apply le_trans _ (le_add_of_nonneg_left (exp_pos _).le)
      rw [Real.exp_le_exp,neg_mul,←mul_neg]
      exact mul_le_mul_of_nonneg_left h hpos
  have hbound : ((exceptional n z b).card:ℝ) * exp (2*(z:ℝ)^2) ≤
      2 * exp ((z:ℝ)^2/2) * 2^(n^2) := by
    calc
      _ = ∑ _k ∈ exceptional n z b, exp (2*(z:ℝ)^2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ k ∈ exceptional n z b, f k := sum_le_sum hlarge
      _ ≤ ∑ k, f k := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => add_nonneg (exp_pos _).le (exp_pos _).le)
      _ ≤ _ := by
        rw [expect_eq_sum_div_card,card_univ,show Fintype.card (Index (n^2)) = 2^(n^2)
          by simp [Index],Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity)] at hmean
        exact hmean
  suffices ((exceptional n z b).card:ℝ) * 2^(z^2) ≤ 2 * 2^(n^2) by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (exp_pos ((z:ℝ)^2/2))
  rw [mul_assoc]
  apply le_trans _ (hbound.trans_eq (by ring))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_right (Cube.two_pow_le_exp (z^2)) (exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp,Nat.cast_pow]
  nlinarith [sq_nonneg (z:ℝ)]

end CDComplexity.Walsh
