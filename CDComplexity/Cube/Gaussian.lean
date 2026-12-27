import CDComplexity.Cube.Box

/-!
# Gaussian weights on a finite ball

We only need finite sums. Translating a ball preserves its cardinality,
and all points lost in the translation have at least as much weight as
all points gained. Completing the square gives the tail estimate.
We test the coordinate directions as well, leaving room to translate
the selected points inside the ball.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Finset Real

variable {I X : Type} [Fintype I] {k w t r a : ℕ}

def ball (k r : ℕ) : Finset (Point k) :=
  (box k r).filter fun x => energy x ≤ r

theorem ball_mem {x : Point k} : x ∈ ball k r ↔ energy x ≤ r := by
  refine ⟨fun h => (mem_filter.mp h).2, fun hx => mem_filter.mpr ⟨box_mem.mpr ?_,hx⟩⟩
  intro i
  exact (single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
    ((mass_le_energy x).trans hx)

theorem ball_nonempty (k r : ℕ) : (ball k r).Nonempty :=
  ⟨0,ball_mem.mpr (by simp)⟩

/-- A sum of the largest values of f among sets of this cardinality. -/
theorem largest_sum {S T : Finset X} (h : S.card = T.card) (f : X → ℝ) (c : ℝ)
    (hi : ∀ x ∈ T, c ≤ f x) (ho : ∀ x ∉ T, f x ≤ c) :
    ∑ x ∈ S, f x ≤ ∑ x ∈ T, f x := by
  classical
  have hc : (S \ T).card = (T \ S).card := by
    rw [card_sdiff,card_sdiff,h,inter_comm]
  have hz : ∑ x ∈ S \ T, f x ≤ ∑ x ∈ T \ S, f x := by
    calc
      _ ≤ ∑ _x ∈ S \ T, c := sum_le_sum fun x hx => ho x (mem_sdiff.mp hx).2
      _ = ∑ _x ∈ T \ S, c := by rw [sum_const,sum_const,hc]
      _ ≤ _ := sum_le_sum fun x hx => hi x (mem_sdiff.mp hx).1
  have h₁ := sum_sdiff (inter_subset_left (s₁ := S) (s₂ := T)) (f := f)
  have h₂ := sum_sdiff (inter_subset_right (s₁ := S) (s₂ := T)) (f := f)
  rw [sdiff_inter_self_left] at h₁
  rw [sdiff_inter_self_right] at h₂
  exact h₁.symm.trans_le ((add_le_add_left hz _).trans_eq h₂)

def density (w : ℕ) (x : Point k) : ℝ := exp (-(energy x : ℝ)/(4*w))

theorem density_pos (w : ℕ) (x : Point k) : 0 < density w x := exp_pos _

theorem translate_sum (hw : 0 < w) (v : Point k) (r : ℕ) :
    ∑ x ∈ ball k r, density w (x-v) ≤ ∑ x ∈ ball k r, density w x := by
  let e : Point k ↪ Point k := ⟨fun x => x-v,fun _ _ h => sub_left_inj.mp h⟩
  have hs : ∑ x ∈ (ball k r).map e, density w x = ∑ x ∈ ball k r, density w (x-v) :=
    sum_map _ _ _
  rw [← hs]
  refine largest_sum (card_map e) (density w) (exp (-(r:ℝ)/(4*w))) ?_ ?_
  · intro x hx
    rw [density,exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact neg_le_neg (by exact_mod_cast ball_mem.mp hx)
  · intro x hx
    rw [density,exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact neg_le_neg (by exact_mod_cast (not_le.mp (mt ball_mem.mpr hx)).le)

theorem translate_energy (x v : Point k) (a : ℕ) :
    energy (x - (a:ℤ) • v) =
      energy x + (a:ℤ)^2*energy v - 2*a*inner x v := by
  rw [energy_sub]
  have he : energy ((a:ℤ) • v) = (a:ℤ)^2*energy v := by
    simp [energy,mul_pow,mul_sum]
  have hi : inner x ((a:ℤ) • v) = (a:ℤ)*inner x v := by
    simp [inner,mul_sum,mul_left_comm]
  rw [he,hi,mul_assoc]

theorem large_dot (hk : 0 < k) (ht : 1 ≤ t) (hw : w = 10000*k*t)
    {x v : Point k} (hv : energy v ≤ k) (hx : (w:ℤ) ≤ inner x v) :
    exp (100*t) * density w x ≤ density w (x - (↑(1000*t:ℕ) : ℤ) • v) := by
  have hw' : 0 < (w:ℝ) := by rw [hw];positivity
  rw [density,density,←exp_add,exp_le_exp,translate_energy,← le_sub_iff_add_le,←sub_div,
    le_div_iff₀ (by positivity)]
  have h₁ : (w:ℝ) ≤ (inner x v:ℝ) := by exact_mod_cast hx
  have h₂ : (energy v:ℝ) ≤ k := by exact_mod_cast hv
  push_cast
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (t:ℝ) by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (t:ℝ))
  have h₅ : (w:ℝ) = 10000*k*t := by exact_mod_cast hw
  rw [h₅] at h₃ ⊢
  linarith [show 0 ≤ (k:ℝ)*t^2 by positivity]

def charge (w t : ℕ) (v : I → Point k) (x : Point k) : ℝ :=
  ∑ i, (density w (x - (↑(1000*t:ℕ) : ℤ) • v i) +
    density w (x - (↑(1000*t:ℕ) : ℤ) • (-v i)))

theorem charge_sum (hw : 0 < w) (v : I → Point k) (r t : ℕ) :
    ∑ x ∈ ball k r, charge w t v x ≤
      2 * Fintype.card I * ∑ x ∈ ball k r, density w x := by
  unfold charge
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : I, ((∑ x ∈ ball k r, density w x) + ∑ x ∈ ball k r, density w x) := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_add_distrib]
      exact add_le_add (translate_sum hw _ _) (translate_sum hw _ _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul];ring

theorem charge_detect (hk : 0 < k) (ht : 1 ≤ t) (hw : w = 10000*k*t)
    {x : Point k} {v : I → Point k} (i : I) (hv : energy (v i) ≤ k)
    (hx : (w:ℤ) < |inner x (v i)|) : exp (100*t) * density w x ≤ charge w t v x := by
  unfold charge
  refine le_trans ?_ (single_le_sum (fun _ _ => add_nonneg (density_pos _ _).le
    (density_pos _ _).le) (mem_univ i))
  rcases lt_abs.mp hx with hp | hn
  · exact (large_dot hk ht hw hv hp.le).trans (le_add_of_nonneg_right (density_pos _ _).le)
  · have h : (w:ℤ) ≤ inner x (-v i) := by
      rw [show inner x (-v i) = -inner x (v i) by simp [inner,mul_neg,sum_neg_distrib]]
      omega
    exact (large_dot hk ht hw (by rw [energy_neg];exact hv) h).trans
      (le_add_of_nonneg_left (density_pos _ _).le)

theorem many_small (hk : 0 < k) (ht : 1 ≤ t) (hw : w = 10000*k*t)
    (hi : Fintype.card I ≤ 2^(50*t)) {v : I → Point k} (hv : ∀ i, energy (v i) ≤ k) (r : ℕ) :
    ∃ S ⊆ ball k r, (∑ x ∈ ball k r, density w x) ≤ 2 * (∑ x ∈ S, density w x) ∧
      ∀ x ∈ S, ∀ i, |inner x (v i)| ≤ w := by
  classical
  let T := ball k r
  let S := T.filter fun x => charge w t v x < exp (100*t) * density w x
  have hs : S ⊆ T := filter_subset _ _
  refine ⟨S,hs,?_,fun x hx i => le_of_not_gt fun h =>
    (mem_filter.mp hx).2.not_ge (charge_detect hk ht hw i (hv i) h)⟩
  have hc : 4 * (Fintype.card I:ℝ) ≤ exp (100*t) := by
    have h : 4 * Fintype.card I ≤ 2^(100*t) := by
      calc
        _ ≤ 2^2 * 2^(50*t) := Nat.mul_le_mul_left 4 hi
        _ ≤ _ := by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (show 4 * (Fintype.card I:ℝ) ≤ 2^(100*t) by exact_mod_cast h).trans
      (by simpa using two_pow_le_exp (100*t))
  have hb : exp (100*t) * ∑ x ∈ T \ S, density w x ≤
      2 * Fintype.card I * ∑ x ∈ T, density w x := by
    apply le_trans _ (charge_sum (show 0 < w by rw [hw];positivity) v r t)
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show T \ S ⊆ T from sdiff_subset)
      (fun x _ _ => sum_nonneg (fun _ _ => add_nonneg (density_pos _ _).le (density_pos _ _).le)))
    exact sum_le_sum fun x hx => le_of_not_gt fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have hn : 0 ≤ ∑ x ∈ T, density w x := sum_nonneg fun _ _ => (density_pos _ _).le
  apply le_of_mul_le_mul_left _ (exp_pos (100*t))
  have he := congrArg (fun b : ℝ => exp (100*t) * b) (sum_sdiff hs (f := density w))
  change exp (100*t) * (∑ x ∈ T, density w x) ≤ _
  linarith [mul_le_mul_of_nonneg_right hc hn]

end CDComplexity.Cube
