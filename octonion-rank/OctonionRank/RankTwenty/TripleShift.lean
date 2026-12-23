module

public import OctonionRank.RankTwenty.TripleJoint

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable [Algebra ℚ R] {x y z l t u v w : Rˣ}

omit [Algebra ℚ R] in
theorem unit_near (hn : ∃ k, I^k = ⊥) (hu : IsUnit b) (ha : a-b ∈ I) : IsUnit a := by
  obtain ⟨k,hk⟩ := hn
  have hp : IsNilpotent (a-b) := by
    have hh := mono_pow ha k
    rw [hk,Submodule.mem_bot] at hh
    exact ⟨_,hh⟩
  simpa using hp.isUnit_add_right_of_commute hu (Commute.all _ _)

theorem root_two (hn : ∃ k, I^k = ⊥) (hx : loss x ∈ I) (he : x^2 = 1) : x = 1 := by
  have hu : IsUnit ((x:R)+1) := by
    apply unit_near hn (unit_of_nat 2 (by decide))
    norm_num
    rw [show (x:R)+1-2 = -loss x by unfold loss; ring]
    exact I.neg_mem hx
  have he' : (x:R)^2 = 1 := by simpa using congrArg Units.val he
  apply Units.ext
  rw [Units.val_one,← sub_eq_zero]
  apply hu.mul_right_eq_zero.mp
  linear_combination he'

theorem root_four (hn : ∃ k, I^k = ⊥) (hx : loss x ∈ I) (he : x^4 = 1) : x = 1 :=
  root_two hn hx (root_two hn (by rw [pow_two]; exact loss_mem_mul hx hx)
    (by rw [← pow_mul]; exact he))

theorem joint_shift (hn : ∃ k, I^k = ⊥) (hl : loss l ∈ I) (ht : loss t ∈ I)
    (hy : y = x*l^3) (ha : y*l = x) (hb : y*t = z)
    (hc : x*t^3*z/y = x) : l = 1 ∧ t = 1 ∧ y = x ∧ z = x := by
  have he : l = 1 := by
    apply root_four hn hl
    apply mul_left_cancel (a := x)
    rw [pow_succ,← mul_assoc,← hy,ha,mul_one]
  have hf : y = x := by rw [hy,he,one_pow,mul_one]
  have hg : t = 1 := by
    apply root_four hn ht
    apply mul_left_cancel (a := x)
    rw [← hb,mul_comm y,← mul_assoc,mul_div_cancel_right] at hc
    rwa [pow_succ,← mul_assoc,mul_one]
  exact ⟨he,hg,hf,by rw [← hb,hf,hg,mul_one]⟩

end
end OctonionRank.RankTwenty.Initial
