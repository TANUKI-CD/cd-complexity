module

public import OctonionRank.RankTwenty.FlagNil

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable [Algebra ℚ R] {X Z U V W A : R}

def rel (U V W : R) := (U-V)^2*(V-W)
def topBase (X Z U V : R) := X^3*Z^6*U^2*V

namespace Roots
variable (p : Roots X Z A U V W)
include p
omit [Algebra ℚ R]

theorem v_cubic : V^3 = (X+Z)*V^2 - (X^2+Z^2)*V + (2*Z^3-2*A-(Z-X)*(X^2+Z^2)) := by
  linear_combination V^2*p.one - V*p.two + p.three

theorem relative_value {b : R} (hx : b*X = 0) (hz : b*Z = 0) (ha : b*A = 0) :
    b * rel U V W = 3*b*U^2*V := by
  have e : b*(U+V+W) = 0 := by rw [p.one,mul_add,hx,hz,zero_add]
  have e' : b*(U*V+U*W+V*W) = 0 := by
    rw [p.two,mul_add,pow_two X,pow_two Z,← mul_assoc,← mul_assoc,hx,hz]; ring
  have e'' : b*(U*V*W) = 0 := by
    rw [p.three]
    linear_combination 2*Z^2*hz - 2*ha - (X^2+Z^2)*hz + (X^2+Z^2)*hx
  unfold rel
  linear_combination (V^2-U*V)*e - (U+2*V)*e' + 6*e''

end Roots

theorem Roots.top (p : Roots X Z A U V W) :
    X^3*Z^6*rel U V W = 3*topBase X Z U V := by
  have h := p.toNine
  rw [p.relative_value,topBase]
  · ring
  · linear_combination h.x4z6
  · linear_combination X^3*h.z7
  apply cancel_nat 2 (by decide)
  norm_num
  linear_combination X^3*Z^5*h.mid + X^3*Z^2*h.z7

end
end OctonionRank.RankTwenty.Initial
