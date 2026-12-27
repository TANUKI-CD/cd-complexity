import CDComplexity.Cube.Configuration
import CDComplexity.Cube.Bits

/-!
# Size of the first and second configurations

A label set of bit length at most t needs only O(t² log(2t)) bits
for a point. The bound on squared norms can be a larger polynomial.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube

def width (c t : ℕ) := c * t^2 * bits t

def Supply (p : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ t, 1 ≤ t → ∀ (I : Type) [Fintype I], Fintype.card I ≤ 2^t →
    ∃ G : Cloud I (p t), Fintype.card G.A ≤ 2^width c t

theorem supply : ∃ p c, Poly p ∧ Supply p c := by
  let k (t : ℕ) := 10^12*t^2
  let w (t : ℕ) := 10000*k t*t
  let r (t : ℕ) := k t*(w t+1)^2
  let s (t : ℕ) := 2*r t+1
  have hk : Poly k := (Poly.linear.pow 2).times _
  have hw : Poly w := (hk.times _).mul .linear
  have hr : Poly r := hk.mul ((hw.add (.const 1)).pow 2)
  have hs : Poly s := (hr.times 2).add (.const 1)
  obtain ⟨b,hb⟩ := hs.width
  refine ⟨_,10^12*b,hk.mul hs,?_⟩
  intro t ht I _ hi
  obtain ⟨G,hG⟩ := config hi ht (k := k t) (w := w t) (r := r t) rfl rfl rfl rfl
  refine ⟨G,hG.trans ?_⟩
  have he : s t ≤ 2^(b * bits t) :=
    (bits_ge _).trans (Nat.pow_le_pow_right (by decide) (hb _ ht))
  refine (Nat.pow_le_pow_left he (k t)).trans ?_
  rw [←pow_mul]
  exact le_of_eq (congrArg ((2:ℕ)^·) (by unfold width k;ring))

theorem width_poly (c : ℕ) : Poly (width c) :=
  ((Poly.linear.pow 2).times c).mul bits_poly

def next (c t : ℕ) := t+7+2*width c t

theorem next_poly (c : ℕ) : Poly (next c) :=
  (Poly.linear.add (.const 7)).add ((width_poly c).times 2)

theorem next_pos (c t : ℕ) : 1 ≤ next c t := by unfold next;omega

theorem width_lower {t : ℕ} (ht : 1 ≤ t) : t ≤ t^2 * bits t := by
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) t).trans (Nat.le_mul_of_pos_right _ (bits_pos ht))

theorem next_le (c : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    next c t ≤ (8+2*c) * t^2 * bits t := by
  have := width_lower ht
  unfold next width
  linarith

theorem cost_lower {t : ℕ} (ht : 1 ≤ t) : t^2 * bits t ≤ t^4 * bits t^3 :=
  Nat.mul_le_mul (Nat.pow_le_pow_right ht (by decide)) (Nat.le_self_pow (by decide) _)

theorem twice_width (c : ℕ) :
    ∃ e : ℕ, ∀ t, 1 ≤ t → width c (next c t) ≤ e*t^4*bits t^3 := by
  obtain ⟨b,hb⟩ := (next_poly c).width
  refine ⟨c*(8+2*c)^2*b,fun t ht => ?_⟩
  calc
    _ ≤ c*((8+2*c) * t^2 * bits t)^2 * (b * bits t) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (next_le c ht) _)) (hb t ht)
    _ = _ := by ring

end CDComplexity.Cube
