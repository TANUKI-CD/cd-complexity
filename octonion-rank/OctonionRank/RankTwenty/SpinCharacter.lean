module

public import OctonionRank.RankTwenty.SpinMatch

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {x z u v w t e : Rˣ} {X Z U V W D : Grade I}

variable {y d : Rˣ}
namespace MatchSpin
variable (s : MatchSpin x z u v w d y)
include s
set_option maxHeartbeats 1000000

theorem y_value : (y:R) = (x:R)*(d:R)^3 := by
  rw [s.y_eq,pow_succ,pow_two,pow_succ,pow_two]
  simp only [Units.val_mul]

theorem h_image :
    (fourSum x z u v w - ↑(z/x))*(d:R) + ↑(z/y) = (z:R)*(8-fourSum x z u v w) := by
  rw [← s.spin.other]
  simpa only [fourSum, add_sub_cancel_right] using s.image

theorem match_eq :
    fourSum x z u v w * denom (loss x) (loss z) (loss d) =
      numer (loss x) (loss z) (loss d) := by
  have h := udiv_mul z y
  rw [s.y_value] at h
  simp only [denom,numer,loss,sub_sub_cancel]
  linear_combination (x:R)*(d:R)^3*s.h_image + (d:R)^4*udiv_mul z x - h

theorem dual_eq :
    fourSum x z u v w * dualDenom (loss z) (loss d) =
      dualNumer (loss x) (loss z) (loss d) := by
  have h := udiv_mul y z
  rw [s.y_value] at h
  have he := s.dual
  rw [s.spin.other] at he
  simp only [dualDenom,dualNumer,loss,sub_sub_cancel]
  linear_combination -(z:R)*he + (z:R)*s.spin.dual - udiv_mul x z + (d:R)*h

theorem opposite_eq :
    symTest z y (u*d) (v*d) (w*d) * ((z:R)*y) =
      oppositeLine (loss y) (loss z) - fourSum x z u v w * ((z:R)*y*z) := by
  simp only [symTest,oppositeLine,testLine,loss,sub_sub_cancel,Units.val_mul]
  linear_combination (z:R)*(y:R)*s.image + (y:R)*udiv_mul y z -
    (z:R)*udiv_mul z y + (z:R)*(y:R)*s.spin.other

end MatchSpin

end
end OctonionRank.RankTwenty.Initial
