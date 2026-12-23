module

public import OctonionRank.RankTwenty.IndexFree

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {x z u v w t e : Rˣ} {X Z U V W D : Grade I}

variable {y d : Rˣ}

def fourSum (x z u v w : Rˣ) : R := (u:R) + v + w + ↑(z/x)

def otherSum (x z u v w : Rˣ) : R := ↑(z/u) + ↑(z/v) + ↑(z/w) + (x:R)

def fourDual (x z u v w : Rˣ) : R := (u⁻¹:Rˣ).val + (v⁻¹:Rˣ).val + (w⁻¹:Rˣ).val + ↑(x/z)

theorem udiv_mul (u v : Rˣ) : (↑(u/v):R) * (v:R) = (u:R) := by
  rw [← Units.val_mul,div_mul_cancel]

theorem inv_udiv (u v : Rˣ) : (v:R) * (u⁻¹:Rˣ).val = ↑(v/u) := by
  rw [div_eq_mul_inv,Units.val_mul]

theorem Spin.dual (s : Spin z u v w (z/x)) :
    fourSum x z u v w + fourDual x z u v w = 8 := by
  have hh := s.first
  simp only [tracePair,inv_div] at hh
  unfold fourSum fourDual
  linear_combination hh

theorem Spin.other (s : Spin z u v w (z/x)) :
    otherSum x z u v w = (z:R)*(8-fourSum x z u v w) := by
  rw [← s.dual,add_sub_cancel_left,fourDual,mul_add,mul_add,mul_add,
    inv_udiv,inv_udiv,inv_udiv,mul_comm (z:R) (↑(x/z)),udiv_mul]
  rfl

theorem Spin.sumThree (s : Spin z u v w (z/x)) :
    sum3 (u:R) v w (↑(z/x)) = (z:R)^2*(8-fourSum x z u v w) := by
  have ha (a b c d : Rˣ) (h : a*b*c*d=z^2) :
      (z:R)^2 * (a⁻¹:Rˣ).val = (b:R)*c*d := by
    rw [pow_two] at h
    rw [pow_two,← Units.val_mul,← h]
    simp only [Units.val_mul]
    rw [show (a:R)*b*c*d*(a⁻¹:Rˣ).val = ((a:R)*(a⁻¹:Rˣ).val)*((b:R)*c*d) by ring,
      a.mul_inv,one_mul]
  rw [← s.dual,add_sub_cancel_left,fourDual,mul_add,mul_add,mul_add,← inv_div z x,
    ha u v w (z/x) s.det,ha v u w (z/x) (by rw [mul_comm v u,s.det]),
    ha w u v (z/x) (by rw [← s.det]; ac_rfl),
    ha (z/x) u v w (by rw [← s.det]; ac_rfl)]
  unfold sum3
  ring

set_option maxHeartbeats 1500000 in
theorem Spin.proj (s : Spin z u v w (z/x)) (hd : u*v*w = x*z) :
    fourSum x z u v w * projPart (loss x) (loss z) + projective (loss x) (loss z) = 0 := by
  have hh := s.sumThree
  have he := s.third
  have hh' : (u:R)*v*w = (x:R)*z := by simpa using congrArg Units.val hd
  unfold sum2 at he
  unfold sum3 fourSum at hh
  simp only [projPart,projective,loss,sub_sub_cancel,fourSum]
  have h := udiv_mul z x
  apply z.isUnit.mul_right_eq_zero.mp
  linear_combination
    (x:R)^3*hh - (z:R)*(x:R)^2*he - (x:R)^3*hh' +
      (-(x:R)^2*((u:R)*v + (u:R)*w + (v:R)*w) +
        (z:R)*(x:R)*((u:R)+v+w) - (z:R)^2) * h

/-- The two identifications of the image bundle and of its dual. -/
structure MatchSpin (x z u v w d y : Rˣ) : Prop where
  det : u*v*w = x*z
  spin : Spin z u v w (z/x)
  y_eq : y = x*d^3
  image : ((u:R)+v+w)*(d:R) + ↑(z/y) = otherSum x z u v w
  dual : fourDual x z u v w - ↑(x/z) = (d:R)*(8-otherSum x z u v w - ↑(y/z))

end
end OctonionRank.RankTwenty.Initial
