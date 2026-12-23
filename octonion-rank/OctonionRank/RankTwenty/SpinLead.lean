module

public import OctonionRank.RankTwenty.SpinRoots

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {x z u v w t e : Rˣ} {X Z U V W D : Grade I}

variable {Y : Grade I}
theorem loss_mul (ha : Lead I 1 (loss u) U) (hb : Lead I 1 (loss v) V) :
    Lead I 1 (loss (u*v)) (U+V) := lin_mul ha hb

theorem loss_inv (ha : Lead I 1 (loss u) U) :
    Lead I 1 (loss u⁻¹) (-U) := lin_inv ha u.mul_inv

theorem loss_div (ha : Lead I 1 (loss u) U) (hb : Lead I 1 (loss v) V) :
    Lead I 1 (loss (u/v)) (U-V) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact loss_mul ha (loss_inv hb)

theorem defect_lead (ha : Lead I 1 (loss u) U) : Lead I 2 (defect u) (-(U^2)) := by
  rw [pow_two,← mul_neg U U]
  exact ha.mul (loss_inv ha)

theorem lead_sum2 (ha : Lead I n a X) (hb : Lead I n b Y) (hc : Lead I n c Z) (hd : Lead I n d W) :
    Lead I (n+n) (sum2 a b c d) (sum2 X Y Z W) :=
  (((((ha.mul hb).add (ha.mul hc)).add (ha.mul hd)).add (hb.mul hc)).add (hb.mul hd)).add (hc.mul hd)

theorem lead_sum3 (ha : Lead I n a X) (hb : Lead I n b Y) (hc : Lead I n c Z) (hd : Lead I n d W) :
    Lead I (n+n+n) (sum3 a b c d) (sum3 X Y Z W) :=
  ((((ha.mul hb).mul hc).add ((ha.mul hb).mul hd)).add ((ha.mul hc).mul hd)).add ((hb.mul hc).mul hd)

theorem Lead.vanish (h : Lead I n a X) (he : a = 0) : X = 0 :=
  h.zero_iff.mpr (by rw [he]; exact Submodule.zero_mem _)

theorem orthogonal_of_equations {X Z U V W : R}
    (hs : U+V+W = X+Z)
    (h₂ : -(U^2) + -(V^2) + -(W^2) + -((Z-X)^2) = 0)
    (h₄ : sum2 (-(U^2)) (-(V^2)) (-(W^2)) (-((Z-X)^2)) = 0)
    (h₆ : sum3 (-(U^2)) (-(V^2)) (-(W^2)) (-((Z-X)^2)) = 0)
    (h : U*V*W*(Z-X) = 0) : Orthogonal X Z U V W := by
  unfold sum2 at h₄
  unfold sum3 at h₆
  refine ⟨hs,?_,?_,?_,?_⟩
  · linear_combination -h₂
  · linear_combination h₄
  · linear_combination -h₆
  · linear_combination h

structure Lines (I : Ideal R) (x z u v w : Rˣ) (X Z U V W : Grade I) : Prop where
  det : u*v*w = x*z
  spin : Spin z u v w (z/x)
  x : Lead I 1 (loss x) X
  z : Lead I 1 (loss z) Z
  u : Lead I 1 (loss u) U
  v : Lead I 1 (loss v) V
  w : Lead I 1 (loss w) W

namespace Lines
variable (f : Lines I x z u v w X Z U V W)
include f

theorem one : U+V+W = X+Z := by
  have hh := loss_mul (loss_mul f.u f.v) f.w
  rw [f.det] at hh
  exact hh.eq (loss_mul f.x f.z)

theorem orthogonal [Algebra ℚ R] : Orthogonal X Z U V W := by
  have h := loss_div f.z f.x
  have ha := defect_lead f.u
  have hb := defect_lead f.v
  have hc := defect_lead f.w
  have hd := defect_lead h
  exact orthogonal_of_equations f.one ((((ha.add hb).add hc).add hd).vanish f.spin.two)
    ((lead_sum2 ha hb hc hd).vanish f.spin.four)
    ((lead_sum3 ha hb hc hd).vanish f.spin.six)
    ((((f.u.mul f.v).mul f.w).mul h).vanish f.spin.product)

end Lines

end
end OctonionRank.RankTwenty.Initial
