import CDComplexity.Cube.Geometry
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Finite sign averages

We use the second and fourth moments of a signed sum. This suffices
for a uniform lower tail estimate on its empirical squared norm.
All averages here and below are finite sums over explicit types.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open scoped BigOperators
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

theorem mean_product [DecidableEq I] (f : I → J → ℝ) :
    (𝔼 x : I → J, ∏ i, f i (x i)) = ∏ i, 𝔼 y, f i y := by
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_fun,Nat.cast_pow,
    prod_div_distrib,prod_const,Fintype.prod_sum f]

theorem exp_square {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x^2 := by
  rw [Real.exp_neg, inv_eq_one_div]
  calc
    _ ≤ 1/(x+1) := one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp x)
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_nonneg hx 3]

def sign (b : Bool) : ℤ := if b then -1 else 1

@[simp] theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> simp [sign]
@[simp] theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]
@[simp] theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

section
variable [DecidableEq I]

def signed (c : I → ℝ) (s : Finset I) (x : I → Bool) : ℝ :=
  ∑ i ∈ s, (sign (x i) : ℝ) * c i

def flip (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by ext j; by_cases h : j = i <;> simp [h]
  right_inv x := by ext j; by_cases h : j = i <;> simp [h]

theorem signed_insert (c : I → ℝ) {s : Finset I} {i : I} (hi : i ∉ s)
    (f : ℝ → ℝ) :
    (𝔼 x, f (signed c (insert i s) x)) =
      𝔼 x, (f (signed c s x + c i) + f (signed c s x - c i)) / 2 := by
  let g := fun x => f (signed c (insert i s) x)
  have hav : (𝔼 x, g (flip i x)) = 𝔼 x, g x :=
    Fintype.expect_equiv (flip i) _ _ (fun _ => rfl)
  calc
    _ = 𝔼 x, (g x + g (flip i x)) / 2 := by
      rw [← expect_div, expect_add_distrib,hav]
      change (𝔼 x, g x) = _
      ring
    _ = _ := by
      refine expect_congr rfl fun x _ => ?_
      have h : signed c s (flip i x) = signed c s x := by
        refine sum_congr rfl fun j hj => ?_
        have hn : j ≠ i := by rintro rfl; contradiction
        simp [flip,hn]
      have hf : flip i x i = !(x i) := by simp [flip]
      have hins (y : I → Bool) : signed c (insert i s) y =
          signed c s y + (sign (y i):ℝ)*c i := by simp [signed, hi,add_comm]
      simp only [g,hins,h,hf,sign_not]
      cases x i <;> simp [sign,sub_eq_add_neg,add_comm]

theorem signed_moments (c : I → ℝ) (s : Finset I) :
    (𝔼 x, signed c s x ^ 2) = ∑ i ∈ s, c i^2 ∧
    (𝔼 x, signed c s x ^ 4) ≤ 3 * (∑ i ∈ s, c i^2)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [signed]
  | @insert i s hi ih =>
    rw [signed_insert c hi (fun x => x^2), signed_insert c hi (fun x => x^4), sum_insert hi]
    have h₂ (a b : ℝ) : ((a+b)^2 + (a-b)^2)/2 = a^2 + b^2 := by ring
    have h₄ (a b : ℝ) : ((a+b)^4 + (a-b)^4)/2 = a^4 + a^2*(6*b^2) + b^4 := by ring
    simp only [h₂,h₄,expect_add_distrib,Fintype.expect_const,← expect_mul,ih.1]
    exact ⟨add_comm ..,by nlinarith [ih.2,sq_nonneg (c i^2)]⟩

theorem signed_exp (c : I → ℝ) {D : ℝ} (hd : ∑ i, c i^2 = D) (hp : 0 < D) :
    (𝔼 x, Real.exp (-(signed c univ x ^ 2 / (6*D)))) ≤ Real.exp (-(1/12)) := by
  obtain ⟨h₂,h₄⟩ := signed_moments c univ
  rw [hd] at h₂ h₄
  calc
    _ ≤ 𝔼 x, (1 - signed c univ x ^ 2 / (6*D) + signed c univ x ^ 4 / (6*D)^2) := by
      refine expect_le_expect fun x _ => ?_
      convert exp_square (show 0 ≤ signed c univ x ^ 2 / (6*D) by positivity) using 1
      rw [div_pow,←pow_mul]
    _ ≤ -(1/12) + 1 := by
      rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,←expect_div,
        ←expect_div,h₂]
      apply le_trans (add_le_add_right (div_le_div_of_nonneg_right h₄ (sq_nonneg _)) _)
      field_simp
      linarith
    _ ≤ _ := Real.add_one_le_exp _

end

theorem exists_small_mean [Nonempty I] (f : I → ℝ) {b : ℝ}
    (h : (𝔼 i, f i) < b) : ∃ i, f i < b := by
  by_contra! h'
  exact h.not_ge (le_expect univ_nonempty fun i _ => h' i)

theorem two_pow_le_exp (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [Real.exp_nat_mul, mul_one] using
    (pow_le_pow_left₀ (by norm_num) h n).trans_eq (Real.exp_nat_mul 1 n).symm

end CDComplexity.Cube
