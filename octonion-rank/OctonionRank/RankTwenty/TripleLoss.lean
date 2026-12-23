module

public import OctonionRank.RankTwenty.TripleShift

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable [Algebra ℚ R] {x y z l t u v w : Rˣ}

def jointTest (x u v w : R) :=
  (u+v+w)^2 - (u*v+u*w+v*w) - x*(u+v+w) - 3*x

theorem joint_eliminate (hn : ∃ k, I^k = ⊥) (ha : 1-a ∈ I) (he : (1+a)*b = 7*a-1)
    (hf : b^2+(1-a)*b+1+a^2-11*a=0) : (1-a)^2 = 0 ∧ b = 1+2*a := by
  have hu : IsUnit (a^2-14*a+1) := by
    apply unit_near hn (unit_of_nat 12 (R := R) (by decide)).neg
    norm_num
    rw [show a^2-14*a+1+12 = (13-a)*(1-a) by ring]
    exact I.mul_mem_left _ ha
  have ht : (1-a)^2 = 0 := by
    apply hu.mul_right_eq_zero.mp
    linear_combination (1+a)^2*hf - ((1+a)*b+(7*a-1)+(1-a)*(1+a))*he
  have hv : IsUnit (1+a) := by
    apply unit_near hn (unit_of_nat 2 (by decide))
    norm_num
    rw [show 1+a-2 = -(1-a) by ring]
    exact I.neg_mem ha
  refine ⟨ht,hv.mul_right_inj.mp ?_⟩
  linear_combination he - 2*ht

structure JointRoots (X U V W : R) : Prop where
  sq : X^2 = 0
  one : U+V+W = 2*X
  two : U*V+U*W+V*W = 0
  three : U*V*W = 0

set_option maxHeartbeats 700000 in
theorem joint_roots (hn : ∃ k, I^k = ⊥) (hx : loss x ∈ I)
    (h : MatchSpin x x u v w 1 x) (he : jointTest (x:R) u v w = 0) :
    JointRoots (loss x) (loss u) (loss v) (loss w) := by
  have hi := h.image
  rw [h.spin.other,fourSum,div_self',Units.val_one,mul_one] at hi
  have ht := h.spin.third
  rw [sum2,div_self',Units.val_one] at ht
  have hd : (u:R)*v*w=(x:R)*x := by simpa only [Units.val_mul] using congrArg Units.val h.det
  unfold jointTest at he
  have hh : (1+(x:R))*((u:R)+v+w) = 7*(x:R)-1 := by linear_combination hi
  obtain ⟨hs,hb⟩ := joint_eliminate hn hx hh (by linear_combination he + ht)
  refine ⟨hs,?_,?_,?_⟩
  · unfold loss; linear_combination -hb
  · unfold loss; linear_combination ht - 3*hb - hs
  unfold loss
  linear_combination ht - 2*hb - 2*hs - hd

end
end OctonionRank.RankTwenty.Initial
