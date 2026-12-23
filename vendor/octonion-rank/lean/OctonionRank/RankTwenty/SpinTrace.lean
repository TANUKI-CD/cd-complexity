module

public import OctonionRank.RankTwenty.FlagCharacter

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {x z u v w t e : Rˣ} {X Z U V W D : Grade I}

def traceSquare (x : Rˣ) := (x:R)^2 + (↑x⁻¹:R)^2

theorem trace_square (x : Rˣ) : (tracePair x)^2 = traceSquare x + 2 := by
  unfold tracePair traceSquare
  linear_combination 2*x.mul_inv

theorem alt_identity [Algebra ℚ R]
    (h₁ : tracePair u + tracePair v + tracePair w + tracePair e = 8)
    (h₂ : traceSquare u + traceSquare v + traceSquare w + traceSquare e = 8) :
    sum2 (tracePair u) (tracePair v) (tracePair w) (tracePair e) = 24 := by
  apply sub_eq_zero.mp
  apply cancel_nat 2 (by decide)
  norm_num
  unfold sum2
  linear_combination
    (tracePair u + tracePair v + tracePair w + tracePair e + 8)*h₁ -
      trace_square u - trace_square v - trace_square w - trace_square e - h₂

theorem trace_div (z u : Rˣ) :
    (z:R)*tracePair (z/u) = (z:R)^2 * ↑u⁻¹ + (u:R) := by
  rw [tracePair,inv_div,← inv_udiv,mul_add,mul_comm (z:R) (↑(u/z)),udiv_mul]
  ring

theorem det_inv (hd : u*v*w = x*z) : (x:R)*(z:R)*(↑u⁻¹:R) = (v:R)*w := by
  rw [← Units.val_mul,← hd,Units.val_mul,Units.val_mul]
  linear_combination (v:R)*w*u.mul_inv

theorem xyz (z x : Rˣ) : x*z*(z/x) = z^2 := by
  rw [mul_comm x,mul_assoc,mul_comm x,div_mul_cancel,pow_two]

theorem det_inv_four (hd : u*v*w*e = z^2) :
    (z:R)^2 * (↑u⁻¹:R) = (v:R)*w*e := by
  rw [pow_two] at hd
  rw [pow_two,← Units.val_mul,← hd]
  simp only [Units.val_mul]
  linear_combination (v:R)*w*e*u.mul_inv

theorem b_identity (hd : u*v*w = x*z)
    (h : tracePair x + tracePair (z/u) + tracePair (z/v) + tracePair (z/w) = 8) :
    (u:R) + v + w + ↑(z/x) + sum3 (u:R) v w ↑(z/x) = 8*(z:R) := by
  have he : u*v*w*(z/x) = z^2 := by rw [hd,xyz]
  have hb := congrArg ((z:R)*·) h
  simp only [mul_add,trace_div] at hb
  rw [show tracePair x = (x:R)+↑x⁻¹ from rfl,mul_add,inv_udiv,det_inv_four he,
    det_inv_four (show v*u*w*(z/x)=z^2 by rw [mul_comm v u,he]),
    det_inv_four (show w*u*v*(z/x)=z^2 by rw [← he]; ac_rfl)] at hb
  have hh : (u:R)*v*w = (x:R)*z := by simpa using congrArg Units.val hd
  unfold sum3
  linear_combination hb + hh

theorem c_line (u v w x z : Rˣ) (hd : u*v*w = x*z) :
    (z:R)*tracePair (x/u) = (v:R)*w + (u:R)*↑(z/x) := by
  rw [tracePair,inv_div,← inv_udiv,← inv_udiv,← inv_udiv]
  linear_combination det_inv hd

theorem c_identity (hd : u*v*w = x*z)
    (h : tracePair z + tracePair (x/u) + tracePair (x/v) + tracePair (x/w) = 8) :
    sum2 (u:R) v w ↑(z/x) = 8*(z:R)-1-(z:R)^2 := by
  have hc := congrArg ((z:R)*·) h
  simp only [mul_add,c_line _ _ _ _ _ hd,
    c_line _ _ _ _ _ (show v*u*w=x*z by rw [mul_comm v u,hd]),
    c_line _ _ _ _ _ (show w*u*v=x*z by rw [← hd]; ac_rfl)] at hc
  rw [tracePair,mul_add,z.mul_inv] at hc
  unfold sum2
  linear_combination hc

end
end OctonionRank.RankTwenty.Initial
