import CDComplexity.Consequences.Separation

/-!
# Further consequences and the linear-rank question

The equivalence below is unconditional when two is invertible.
Neither direction supplies a linear bound for its premise.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Filter Topology Asymptotics OpenTanuki
universe u

theorem ArithmeticUpper.sublog {f : ℕ → ℕ} (hf : ArithmeticUpper f) :
    Tendsto (fun n : ℕ => (f n:ℝ) / (n * (2:ℝ)^n)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hf⟩ := hf (1/4) (by norm_num)
  rw [show (1/2+1/4:ℝ) = 3/4 by norm_num] at hf
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (ht.const_div_atTop (B*2^(3/4:ℝ)))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have he : (n:ℝ)^(3/4:ℝ) * (n:ℝ)^(1/4:ℝ) = n := by
    rw [← Real.rpow_add hp];norm_num
  have hu := (hf n).trans (mul_le_mul_of_nonneg_left (growth_le hn (by norm_num)) (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right hu (by positivity))
  exact le_of_eq (by linear_combination B*2^n*2^(3/4:ℝ) * he)

variable {R : Type u} [CommRing R]

theorem mirror_sublog [Nontrivial R] (h2 : IsUnit (2:R)) :
    Tendsto (fun n : ℕ => (omegaArith R n:ℝ) / (n * (2:ℝ)^n)) atTop (𝓝 0) :=
  (arithmetic_upper h2).2.2.sublog

theorem rank_lower [Nontrivial R] (h2 : IsUnit (2:R)) (n : ℕ) :
    2^n ≤ cdRank R n ∧ 2^n-1 ≤ omegaRank R n ∧ 2*2^n ≤ tensorRank (loopTensor R n) :=
  ⟨(theoremD h2 n).1.trans (formalRank_le_tensorRank _),
   (theoremD_mirrors h2 n).1.trans (formalRank_le_tensorRank _),
   (loop_formal h2 n).1.trans (formalRank_le_tensorRank _)⟩

def LinearRank (r : ℕ → ℕ) :=
  (fun n => (r n:ℝ)) =O[atTop] (fun n => (2:ℝ)^n)

theorem linearRank_iff (r : ℕ → ℕ) : LinearRank r ↔
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (r n:ℝ) ≤ C * 2^n := by
  simp only [LinearRank,isBigO_iff',Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)]

/-- Section 10. Removing the iterated logarithm for either exact-rank
problem would remove it for the other one as well. -/
theorem linear_rank_iff (h2 : IsUnit (2:R)) :
    LinearRank (cdRank R) ↔ LinearRank (omegaRank R) := by
  rw [linearRank_iff,linearRank_iff]
  constructor
  · rintro ⟨C,hC,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    refine ⟨1+12*C,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have hu : (omegaRank R n:ℝ) ≤ 2^n + 3*(cdRank R (n+2):ℝ) := by
      exact_mod_cast (rank_backward_sharp h2 n).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (cost_le_three R)) _)
    have he := hN (n+2) (by omega)
    rw [pow_add] at he
    linarith
  · rintro ⟨C,hC,h⟩
    refine ⟨3+9*C,by positivity,?_⟩
    filter_upwards [h] with n hn
    have hu : (cdRank R n:ℝ) ≤ 3*2^n + 3*3*(omegaRank R n:ℝ) := by
      exact_mod_cast (rank_forward_sharp h2 n).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (cost_le_three R))) _)
    linarith

end CDComplexity
