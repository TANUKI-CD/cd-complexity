module

public import OctonionRank.RankTwenty.FlagDen4

@[expose] public section
-- Coefficient witnesses for the product of the row and variable factors.
-- All polynomial identities are checked by Lean.
namespace OctonionRank.RankTwenty.Initial
noncomputable section
variable {R : Type*} [CommRing R] {J : Ideal R} {X Z r D : R}
open Jet Numerical


def dj5 (X Z r : R) : Jet R :=
  ⟨7*X + 7*Z,
    34*X^2 + 42*X*Z + 34*Z^2,
    6*r + 113*X^3 + 183*X^2*Z + 183*X*Z^2 + 113*Z^3,
    30*r*X + 30*r*Z + 308*X^4 + 530*X^3*Z + 756*X^2*Z^2 + 530*X*Z^3 + 308*Z^4,
    132*r*X^2 + 120*r*X*Z + 132*r*Z^2 + 671*X^5 + 1275*X^4*Z + 2030*X^3*Z^2 + 2030*X^2*Z^3 + 1275*X*Z^4 + 671*Z^5,
    -16*r^2 + 438*r*X^3 + 550*r*X^2*Z + 532*r*X*Z^2 + 522*r*Z^3 + 1188*X^6 + 2359*X^5*Z + 4445*X^4*Z^2 + 4777*X^3*Z^3 + 4457*X^2*Z^4 + 2347*X*Z^5 + 1188*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem dstep5 (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3) (D : R) :
    Trunc J D (quotientFive X Z r D * cubicA X Z r D * cubicB X Z r D * cubicC X Z r D * cubicD X Z r D * cubicD X Z r D) 14 (dj5 X Z r) := by
  refine stepD hx hz hr (dstep4 hx hz hr D) ?_
  apply Jet.ext <;> simp only [dj5,dj4,Jet.step] <;> ring

def dj6 (X Z r : R) : Jet R :=
  ⟨9*X + 9*Z,
    50*X^2 + 72*X*Z + 50*Z^2,
    5*r + 196*X^3 + 364*X^2*Z + 364*X*Z^2 + 196*Z^3,
    35*r*X + 35*r*Z + 609*X^4 + 1288*X^3*Z + 1722*X^2*Z^2 + 1288*X*Z^3 + 609*Z^4,
    170*r*X^2 + 210*r*X*Z + 170*r*Z^2 + 1547*X^5 + 3619*X^4*Z + 5670*X^3*Z^2 + 5670*X^2*Z^3 + 3619*X*Z^4 + 1547*Z^5,
    -22*r^2 + 655*r*X^3 + 997*r*X^2*Z + 979*r*X*Z^2 + 739*r*Z^3 + 3259*X^6 + 8223*X^5*Z + 14722*X^4*Z^2 + 17121*X^3*Z^3 + 14734*X^2*Z^4 + 8211*X*Z^5 + 3259*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem dstep6 (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3) (D : R) :
    Trunc J D (quotientFive X Z r D * cubicA X Z r D * cubicB X Z r D * cubicC X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D) 17 (dj6 X Z r) := by
  refine stepD hx hz hr (dstep5 hx hz hr D) ?_
  apply Jet.ext <;> simp only [dj6,dj5,Jet.step] <;> ring

def dj7 (X Z r : R) : Jet R :=
  ⟨11*X + 11*Z,
    70*X^2 + 110*X*Z + 70*Z^2,
    4*r + 315*X^3 + 645*X^2*Z + 645*X*Z^2 + 315*Z^3,
    36*r*X + 36*r*Z + 1110*X^4 + 2670*X^3*Z + 3540*X^2*Z^2 + 2670*X*Z^3 + 1110*Z^4,
    200*r*X^2 + 288*r*X*Z + 200*r*Z^2 + 3207*X^5 + 8655*X^4*Z + 13710*X^3*Z^2 + 13710*X^2*Z^3 + 8655*X*Z^4 + 3207*Z^5,
    -27*r^2 + 874*r*X^3 + 1538*r*X^2*Z + 1520*r*X*Z^2 + 958*r*Z^3 + 7767*X^6 + 22909*X^5*Z + 41462*X^4*Z^2 + 49517*X^3*Z^3 + 41474*X^2*Z^4 + 22897*X*Z^5 + 7767*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem dstep7 (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3) (D : R) :
    Trunc J D (quotientFive X Z r D * cubicA X Z r D * cubicB X Z r D * cubicC X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D) 20 (dj7 X Z r) := by
  refine stepD hx hz hr (dstep6 hx hz hr D) ?_
  apply Jet.ext <;> simp only [dj7,dj6,Jet.step] <;> ring

end
end OctonionRank.RankTwenty.Initial
