module

public import OctonionRank.RankTwenty.FlagNum19

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {X Z A U V W r : R}

set_option maxHeartbeats 1000000 in
theorem Nine.value (p : Nine X Z A) :
    2*sixth X Z (2*Z^3-2*A-(Z-X)*(X^2+Z^2))*(A-X*Z^2) = -587*X^3*Z^6 := by
  unfold sixth
  linear_combination
    (54*A*X^2+22*A*X*Z+288*A*Z^2-54*X^3*Z^2-22*X^2*Z^3-460*X*Z^4-398*Z^5)*p.quartic +
    (296*A+172*X^3+668*X^2*Z+240*X*Z^2+400*Z^3)*p.sq +
    (-307*X^3*Z^2-526*X^2*Z^3-727*X*Z^4-57*Z^5)*p.mid +
    (528*X^2-613*X*Z-57*Z^2)*p.z7

theorem Roots.sixth_value [Algebra ℚ R] (p : Roots X Z A U V W) :
    2*sixth X Z (U*V*W)*(A-X*Z^2)*rel U V W = -1761*topBase X Z U V := by
  rw [p.three,p.toNine.value]
  linear_combination -587*p.top

theorem Roots.divA (p : Roots X Z A U V W) (D : R) :
    (D+(U-X))*(D+(V-X))*(D+(W-X)) = cubicA X Z (U*V*W) D := by
  unfold cubicA
  linear_combination (D-X)^2*p.one + (D-X)*p.two

theorem Roots.divB (p : Roots X Z A U V W) (D : R) :
    (D+(2*U-Z))*(D+(2*V-Z))*(D+(2*W-Z)) = cubicB X Z (U*V*W) D := by
  unfold cubicB
  linear_combination 2*(D-Z)^2*p.one + 4*(D-Z)*p.two

theorem Roots.divC (p : Roots X Z A U V W) (D : R) :
    (D+(X-U))*(D+(X-V))*(D+(X-W)) = cubicC X Z (U*V*W) D := by
  unfold cubicC
  linear_combination -(D+X)^2*p.one + (D+X)*p.two

theorem Roots.divD (p : Roots X Z A U V W) (D : R) :
    (D+(X+Z-U))*(D+(X+Z-V))*(D+(X+Z-W)) = cubicD X Z (U*V*W) D := by
  unfold cubicD
  linear_combination -(D+X+Z)^2*p.one + (D+X+Z)*p.two

end
end OctonionRank.RankTwenty.Initial
