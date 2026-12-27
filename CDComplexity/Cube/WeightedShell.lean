import CDComplexity.Cube.Gaussian
import CDComplexity.Cube.Shell

/-!
# Selecting a thin shell by weighted counting

A point of bin j has weight at most exp(-j/4). On the seven neighboring
bins this reference weight is at most three times the actual weight.
Thus a set carrying half the weight has some nonempty shell whose
three-bin enlargement costs a factor at most 42.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Finset Real

variable {k w : ℕ} {j : ℤ}

def reference (j : ℤ) := exp (-(j:ℝ)/4)

theorem reference_upper (hw : 0 < w) (x : Point k) :
    density w x ≤ reference (bin w x) := by
  have h : (bin w x:ℝ)*w ≤ (energy x:ℝ) := by
    exact_mod_cast (bin_bounds (by omega : 0 < (w:ℤ)) x).1
  rw [density,reference,exp_le_exp]
  field_simp
  linarith

theorem reference_lower (hw : 0 < w) {x : Point k} (hx : |bin w x - j| ≤ 3) :
    reference j ≤ 3 * density w x := by
  have h : (energy x:ℝ) < (bin w x:ℝ)*w + w := by
    exact_mod_cast (bin_bounds (by omega : 0 < (w:ℤ)) x).2
  have hj : (bin w x:ℝ) - j ≤ 3 := by exact_mod_cast (abs_le.mp hx).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (density_pos w x).le)
  rw [reference,density,←exp_add,exp_le_exp]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) w)]

theorem total_enlarged (hw : 0 < w) (J : Finset ℤ) (T : Finset (Point k)) :
    ∑ j ∈ J, reference j * ((T.filter fun x => |bin w x - j| ≤ 3).card:ℝ) ≤
      21 * ∑ x ∈ T, density w x := by
  have hm (s : Finset (Point k)) (j : ℤ) :
      reference j * (s.card:ℝ) = ∑ _x ∈ s, reference j := by simp [mul_comm]
  simp_rw [hm,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [←sum_filter]
  let S := J.filter fun j => |bin w x - j| ≤ 3
  have hs : S.card ≤ 7 := by
    have hi : S ⊆ Icc (bin w x - 3) (bin w x + 3) := by
      intro j hj
      have := abs_le.mp (mem_filter.mp hj).2
      rw [mem_Icc]
      omega
    apply (card_le_card hi).trans
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ ∑ _j ∈ S, 3 * density w x :=
      sum_le_sum fun _ hj => reference_lower hw (mem_filter.mp hj).2
    _ ≤ 7 * (3 * density w x) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
        (mul_nonneg (by norm_num) (density_pos _ _).le)
    _ = _ := by ring

theorem weighted_shell (hw : 0 < w) {S T : Finset (Point k)} (ht : T.Nonempty)
    (hs : (∑ x ∈ T, density w x) ≤ 2 * (∑ x ∈ S, density w x)) :
    ∃ j : ℤ, (S.filter (fun x => bin w x = j)).Nonempty ∧
      (T.filter (fun x => |bin w x - j| ≤ 3)).card ≤ 64*(S.filter (fun x => bin w x = j)).card := by
  let J := S.image (bin w)
  have ha : (∑ x ∈ S, density w x) ≤
      ∑ j ∈ J, reference j * ((S.filter fun x => bin w x = j).card:ℝ) := by
    apply (sum_le_sum (s := S) (fun x _ => reference_upper hw x)).trans
    rw [←sum_fiberwise_of_maps_to' (s := S) (t := J) (g := bin w)
      (fun x hx => mem_image_of_mem _ hx) reference]
    exact sum_le_sum fun _ _ => by simp [mul_comm]
  by_contra! h
  have hb : 64 * (∑ x ∈ S, density w x) ≤ 21 * ∑ x ∈ T, density w x := by
    refine (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 64)).trans ?_
    apply le_trans _ (total_enlarged hw J T)
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨x,hx,he⟩ := mem_image.mp hj
    have hc := (h j ⟨x,mem_filter.mpr ⟨hx,he⟩⟩).le
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (exp_pos _).le
  have hp : 0 < ∑ x ∈ T, density w x := sum_pos (fun x _ => density_pos _ _) ht
  linarith

end CDComplexity.Cube
