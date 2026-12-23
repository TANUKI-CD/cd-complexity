module

public import OctonionRank.RankTwenty.FlagDen1

@[expose] public section
-- Coefficient witnesses for the product of the row and variable factors.
-- All polynomial identities are checked by Lean.
namespace OctonionRank.RankTwenty.Initial
noncomputable section
variable {R : Type*} [CommRing R] {J : Ideal R} {X Z r D : R}
open Jet Numerical


def dj2 (X Z r : R) : Jet R :=
  ⟨X + 4*Z,
    10*X^2 + X*Z + 17*Z^2,
    9*r + 28*X^2*Z - 2*X*Z^2 + 36*Z^3,
    -9*r*X + 21*r*Z + 45*X^4 - 19*X^3*Z + 125*X^2*Z^2 - 23*X*Z^3 + 85*Z^4,
    90*r*X^2 - 32*r*X*Z + 109*r*Z^2 - 45*X^5 + 91*X^4*Z - 125*X^3*Z^2 + 193*X^2*Z^3 - 81*X*Z^4 + 104*Z^5,
    8*r^2 - 81*r*X^3 + 213*r*X^2*Z - 146*r*X*Z^2 + 298*r*Z^3 + 85*X^6 - 150*X^5*Z + 310*X^4*Z^2 - 305*X^3*Z^3 + 336*X^2*Z^4 - 167*X*Z^5 + 104*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem dstep2 (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3) (D : R) :
    Trunc J D (quotientFive X Z r D * cubicA X Z r D * cubicB X Z r D) 5 (dj2 X Z r) := by
  refine stepB hx hz hr (dstep1 hx hz hr D) ?_
  apply Jet.ext <;> simp only [dj2,dj1,Jet.step] <;> ring

def dj3 (X Z r : R) : Jet R :=
  ⟨3*X + 3*Z,
    14*X^2 + 6*X*Z + 14*Z^2,
    8*r + 23*X^3 + 25*X^2*Z + 25*X*Z^2 + 23*Z^3,
    8*r*X + 8*r*Z + 66*X^4 + 22*X^3*Z + 132*X^2*Z^2 + 22*X*Z^3 + 66*Z^4,
    80*r*X^2 + 80*r*Z^2 + 55*X^5 + 55*X^4*Z + 110*X^3*Z^2 + 110*X^2*Z^3 + 55*X*Z^4 + 55*Z^5,
    -r^2 + 90*r*X^3 + 82*r*X^2*Z + 64*r*X*Z^2 + 174*r*Z^3 + 85*X^6 - 23*X^5*Z + 272*X^4*Z^2 - 43*X^3*Z^3 + 284*X^2*Z^4 - 35*X*Z^5 + 85*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem dstep3 (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3) (D : R) :
    Trunc J D (quotientFive X Z r D * cubicA X Z r D * cubicB X Z r D * cubicC X Z r D) 8 (dj3 X Z r) := by
  refine stepC hx hz hr (dstep2 hx hz hr D) ?_
  apply Jet.ext <;> simp only [dj3,dj2,Jet.step] <;> ring

def dj4 (X Z r : R) : Jet R :=
  ⟨5*X + 5*Z,
    22*X^2 + 20*X*Z + 22*Z^2,
    7*r + 58*X^3 + 78*X^2*Z + 78*X*Z^2 + 58*Z^3,
    21*r*X + 21*r*Z + 143*X^4 + 164*X^3*Z + 306*X^2*Z^2 + 164*X*Z^3 + 143*Z^4,
    98*r*X^2 + 42*r*X*Z + 98*r*Z^2 + 247*X^5 + 347*X^4*Z + 598*X^3*Z^2 + 598*X^2*Z^3 + 347*X*Z^4 + 247*Z^5,
    -9*r^2 + 251*r*X^3 + 257*r*X^2*Z + 239*r*X*Z^2 + 335*r*Z^3 + 350*X^6 + 421*X^5*Z + 1115*X^4*Z^2 + 845*X^3*Z^3 + 1127*X^2*Z^4 + 409*X*Z^5 + 350*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem dstep4 (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3) (D : R) :
    Trunc J D (quotientFive X Z r D * cubicA X Z r D * cubicB X Z r D * cubicC X Z r D * cubicD X Z r D) 11 (dj4 X Z r) := by
  refine stepD hx hz hr (dstep3 hx hz hr D) ?_
  apply Jet.ext <;> simp only [dj4,dj3,Jet.step] <;> ring

end
end OctonionRank.RankTwenty.Initial
