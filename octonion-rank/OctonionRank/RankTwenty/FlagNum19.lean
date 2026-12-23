module

public import OctonionRank.RankTwenty.FlagNum15

@[expose] public section
-- Coefficient witnesses for the product of the row and variable factors.
-- All polynomial identities are checked by Lean.
namespace OctonionRank.RankTwenty.Initial
noncomputable section
variable {R : Type*} [CommRing R] {J : Ideal R} {X Z r D : R}
open Jet Numerical


def nj16 (X Z : R) : Jet R :=
  ⟨16*X + 16*Z,
    136*X^2 + 240*X*Z + 136*Z^2,
    800*X^3 + 1920*X^2*Z + 1920*X*Z^2 + 800*Z^3,
    3620*X^4 + 10640*X^3*Z + 14520*X^2*Z^2 + 10640*X*Z^3 + 3620*Z^4,
    13328*X^5 + 45360*X^4*Z + 76160*X^3*Z^2 + 76160*X^2*Z^3 + 45360*X*Z^4 + 13328*Z^5,
    41328*X^6 + 157248*X^5*Z + 307440*X^4*Z^2 + 378560*X^3*Z^3 + 307440*X^2*Z^4 + 157248*X*Z^5 + 41328*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep16 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 16) 26 (nj16 X Z) := by
  refine nstep (n := 15) hx hz (nstep15 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj16,nj15,Jet.step] <;> ring

def nj17 (X Z : R) : Jet R :=
  ⟨17*X + 17*Z,
    153*X^2 + 272*X*Z + 153*Z^2,
    952*X^3 + 2312*X^2*Z + 2312*X*Z^2 + 952*Z^3,
    4556*X^4 + 13600*X^3*Z + 18632*X^2*Z^2 + 13600*X*Z^3 + 4556*Z^4,
    17748*X^5 + 61540*X^4*Z + 104040*X^3*Z^2 + 104040*X^2*Z^3 + 61540*X*Z^4 + 17748*Z^5,
    58276*X^6 + 226576*X^5*Z + 447100*X^4*Z^2 + 552160*X^3*Z^3 + 447100*X^2*Z^4 + 226576*X*Z^5 + 58276*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep17 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 17) 28 (nj17 X Z) := by
  refine nstep (n := 16) hx hz (nstep16 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj17,nj16,Jet.step] <;> ring

def nj18 (X Z : R) : Jet R :=
  ⟨18*X + 18*Z,
    171*X^2 + 306*X*Z + 171*Z^2,
    1122*X^3 + 2754*X^2*Z + 2754*X*Z^2 + 1122*Z^3,
    5661*X^4 + 17136*X^3*Z + 23562*X^2*Z^2 + 17136*X*Z^3 + 5661*Z^4,
    23256*X^5 + 82008*X^4*Z + 139536*X^3*Z^2 + 139536*X^2*Z^3 + 82008*X*Z^4 + 23256*Z^5,
    80580*X^6 + 319464*X^5*Z + 635868*X^4*Z^2 + 787440*X^3*Z^3 + 635868*X^2*Z^4 + 319464*X*Z^5 + 80580*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep18 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 18) 30 (nj18 X Z) := by
  refine nstep (n := 17) hx hz (nstep17 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj18,nj17,Jet.step] <;> ring

def nj19 (X Z : R) : Jet R :=
  ⟨19*X + 19*Z,
    190*X^2 + 342*X*Z + 190*Z^2,
    1311*X^3 + 3249*X^2*Z + 3249*X*Z^2 + 1311*Z^3,
    6954*X^4 + 21318*X^3*Z + 29412*X^2*Z^2 + 21318*X*Z^3 + 6954*Z^4,
    30039*X^5 + 107559*X^4*Z + 184110*X^3*Z^2 + 184110*X^2*Z^3 + 107559*X*Z^4 + 30039*Z^5,
    109497*X^6 + 441864*X^5*Z + 886635*X^4*Z^2 + 1100784*X^3*Z^3 + 886635*X^2*Z^4 + 441864*X*Z^5 + 109497*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep19 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 19) 32 (nj19 X Z) := by
  refine nstep (n := 18) hx hz (nstep18 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj19,nj18,Jet.step] <;> ring

end
end OctonionRank.RankTwenty.Initial
