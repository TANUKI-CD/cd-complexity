import CDComplexity.SmallPower.Price

/-!
# Weighted cubes with sufficiently many shared columns

For every positive exponent, one fixed grid height and a fixed
linear bound on the number of column bits suffice. The constant
works over all the coefficient rings in Theorem B.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (factors root_power rounding rounding_pos)
universe u

def Long (D : ℕ) (α C : ℝ) : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2:R) →
    ∀ L m : ℕ, 1 ≤ L → D*L ≤ m →
      ∃ c : ℕ, CubeSteps R L m c ∧ (c:ℝ) ≤ C * 2^(m+L) * growth α L

variable {d L m : ℕ} {α : ℝ}

theorem estimate (hd : 2 ≤ d) (hα : 0 < α) (hs : 6 ≤ (d+1:ℝ)*α) :
    Long.{u} (reserve d (length d)) α (unitPrice d (length d) * rounding (length d) α) := by
  intro R _ _ h2 L m hl hm
  let a := length d
  let e := scale d
  have ha : a*a = (d+1)*e := length_eq d
  obtain ⟨z,hz,hc,hu⟩ := root (a := a) (by unfold a length;exact Nat.one_le_pow _ _ (by omega)) hl
  obtain ⟨ρ⟩ := make_plan hl hz (scale_large hd) hc
    (show a*a = (degree a+1)*e by rw [length_degree];exact ha)
  obtain ⟨hb,ht⟩ := fit_all ρ hd (by unfold e scale;exact Nat.one_le_pow _ _ (by omega)) ha rfl hu hm
  have hy : L ≤ (z^e)^(d+1) := by rw [←pow_mul,mul_comm e,←ha];exact hc
  have hp : 0 < Address.copies d (z^e) * (L*2) :=
    Nat.mul_pos (Address.copies_pos d (Nat.one_le_pow _ _ hz)) (by positivity)
  refine ⟨_,ρ.cube_steps (Address.available d (Nat.one_le_pow _ _ hz) hy _ _) hp h2 hb ht,?_⟩
  have hk : ((6*e:ℕ):ℝ) ≤ ((a*a:ℕ):ℝ)*α := by
    rw [ha]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) e)]
  have hr := root_power hz hu hα.le hk
  have h := Nat.cast_le (α := ℝ) |>.mpr (cost_le (d := d) (m := m) rfl ρ)
  apply h.trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (unitPrice d a:ℝ)*2^(m+L))).trans
  exact le_of_eq (by unfold a;ring)

theorem long (hα : 0 < α) :
    ∃ (D : ℕ) (C : ℝ), 0 ≤ C ∧ Long.{u} D α C := by
  obtain ⟨k,hk⟩ := exists_nat_gt (6/α)
  rw [div_lt_iff₀ hα] at hk
  have hs : 6 ≤ (((k+2:ℕ):ℝ)+1)*α := by push_cast;linarith
  have := rounding_pos (length (k+2)) α
  exact ⟨_,_,by positivity,estimate (by omega) hα hs⟩

end CDComplexity.SmallPower
