module

public import OctonionRank.RankTwenty.FlagDen7

@[expose] public section
-- Coefficient witnesses for the product of the row and variable factors.
-- All polynomial identities are checked by Lean.
namespace OctonionRank.RankTwenty.Initial
noncomputable section
variable {R : Type*} [CommRing R] {J : Ideal R} {X Z r D : R}
open Jet Numerical


def dj8 (X Z r : R) : Jet R :=
  ⟨13*X + 13*Z,
    94*X^2 + 156*X*Z + 94*Z^2,
    3*r + 478*X^3 + 1050*X^2*Z + 1050*X*Z^2 + 478*Z^3,
    33*r*X + 33*r*Z + 1891*X^4 + 4972*X^3*Z + 6642*X^2*Z^2 + 4972*X*Z^3 + 1891*Z^4,
    210*r*X^2 + 330*r*X*Z + 210*r*Z^2 + 6127*X^5 + 18315*X^4*Z + 29590*X^3*Z^2 + 29590*X^2*Z^3 + 18315*X*Z^4 + 6127*Z^5,
    -31*r^2 + 1035*r*X^3 + 2017*r*X^2*Z + 1999*r*X*Z^2 + 1119*r*Z^3 + 16716*X^6 + 55153*X^5*Z + 102437*X^4*Z^2 + 124037*X^3*Z^3 + 102449*X^2*Z^4 + 55141*X*Z^5 + 16716*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem dstep8 (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3) (D : R) :
    Trunc J D (quotientFive X Z r D * cubicA X Z r D * cubicB X Z r D * cubicC X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D) 23 (dj8 X Z r) := by
  refine stepD hx hz hr (dstep7 hx hz hr D) ?_
  apply Jet.ext <;> simp only [dj8,dj7,Jet.step] <;> ring

def dj9 (X Z r : R) : Jet R :=
  ⟨15*X + 15*Z,
    122*X^2 + 210*X*Z + 122*Z^2,
    2*r + 693*X^3 + 1603*X^2*Z + 1603*X*Z^2 + 693*Z^3,
    26*r*X + 26*r*Z + 3048*X^4 + 8554*X^3*Z + 11556*X^2*Z^2 + 8554*X*Z^3 + 3048*Z^4,
    188*r*X^2 + 312*r*X*Z + 188*r*Z^2 + 10959*X^5 + 35347*X^4*Z + 58318*X^3*Z^2 + 58318*X^2*Z^3 + 35347*X*Z^4 + 10959*Z^5,
    -34*r^2 + 1046*r*X^3 + 2182*r*X^2*Z + 2164*r*X*Z^2 + 1130*r*Z^3 + 33230*X^6 + 119291*X^5*Z + 227835*X^4*Z^2 + 278625*X^3*Z^3 + 227847*X^2*Z^4 + 119279*X*Z^5 + 33230*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem dstep9 (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3) (D : R) :
    Trunc J D (quotientFive X Z r D * cubicA X Z r D * cubicB X Z r D * cubicC X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D) 26 (dj9 X Z r) := by
  refine stepD hx hz hr (dstep8 hx hz hr D) ?_
  apply Jet.ext <;> simp only [dj9,dj8,Jet.step] <;> ring

def dj10 (X Z r : R) : Jet R :=
  ⟨17*X + 17*Z,
    154*X^2 + 272*X*Z + 154*Z^2,
    r + 968*X^3 + 2328*X^2*Z + 2328*X*Z^2 + 968*Z^3,
    15*r*X + 15*r*Z + 4693*X^4 + 13840*X^3*Z + 18906*X^2*Z^2 + 13840*X*Z^3 + 4693*Z^4,
    122*r*X^2 + 210*r*X*Z + 122*r*Z^2 + 18563*X^5 + 63475*X^4*Z + 106790*X^3*Z^2 + 106790*X^2*Z^3 + 63475*X*Z^4 + 18563*Z^5,
    -36*r^2 + 783*r*X^3 + 1685*r*X^2*Z + 1667*r*X*Z^2 + 867*r*Z^3 + 61937*X^6 + 237403*X^5*Z + 465380*X^4*Z^2 + 573817*X^3*Z^3 + 465392*X^2*Z^4 + 237391*X*Z^5 + 61937*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem dstep10 (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3) (D : R) :
    Trunc J D (quotientFive X Z r D * cubicA X Z r D * cubicB X Z r D * cubicC X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D) 29 (dj10 X Z r) := by
  refine stepD hx hz hr (dstep9 hx hz hr D) ?_
  apply Jet.ext <;> simp only [dj10,dj9,Jet.step] <;> ring

def dj11 (X Z r : R) : Jet R :=
  ⟨19*X + 19*Z,
    190*X^2 + 342*X*Z + 190*Z^2,
    1311*X^3 + 3249*X^2*Z + 3249*X*Z^2 + 1311*Z^3,
    6954*X^4 + 21318*X^3*Z + 29412*X^2*Z^2 + 21318*X*Z^3 + 6954*Z^4,
    30039*X^5 + 107559*X^4*Z + 184110*X^3*Z^2 + 184110*X^2*Z^3 + 107559*X*Z^4 + 30039*Z^5,
    -37*r^2 + 90*r*X^3 + 82*r*X^2*Z + 64*r*X*Z^2 + 174*r*Z^3 + 109417*X^6 + 441841*X^5*Z + 886412*X^4*Z^2 + 1100741*X^3*Z^3 + 886424*X^2*Z^4 + 441829*X*Z^5 + 109417*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem dstep11 (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3) (D : R) :
    Trunc J D (quotientFive X Z r D * cubicA X Z r D * cubicB X Z r D * cubicC X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D) 32 (dj11 X Z r) := by
  refine stepD hx hz hr (dstep10 hx hz hr D) ?_
  apply Jet.ext <;> simp only [dj11,dj10,Jet.step] <;> ring

end
end OctonionRank.RankTwenty.Initial
