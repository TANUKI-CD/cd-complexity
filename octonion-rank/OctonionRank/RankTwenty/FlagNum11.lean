module

public import OctonionRank.RankTwenty.FlagNum7

@[expose] public section
-- Coefficient witnesses for the product of the row and variable factors.
-- All polynomial identities are checked by Lean.
namespace OctonionRank.RankTwenty.Initial
noncomputable section
variable {R : Type*} [CommRing R] {J : Ideal R} {X Z r D : R}
open Jet Numerical


def nj8 (X Z : R) : Jet R :=
  ⟨8*X + 8*Z,
    36*X^2 + 56*X*Z + 36*Z^2,
    112*X^3 + 224*X^2*Z + 224*X*Z^2 + 112*Z^3,
    266*X^4 + 616*X^3*Z + 812*X^2*Z^2 + 616*X*Z^3 + 266*Z^4,
    504*X^5 + 1288*X^4*Z + 2016*X^3*Z^2 + 2016*X^2*Z^3 + 1288*X*Z^4 + 504*Z^5,
    784*X^6 + 2128*X^5*Z + 3808*X^4*Z^2 + 4480*X^3*Z^3 + 3808*X^2*Z^4 + 2128*X*Z^5 + 784*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep8 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 8) 10 (nj8 X Z) := by
  refine nstep (n := 7) hx hz (nstep7 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj8,nj7,Jet.step] <;> ring

def nj9 (X Z : R) : Jet R :=
  ⟨9*X + 9*Z,
    45*X^2 + 72*X*Z + 45*Z^2,
    156*X^3 + 324*X^2*Z + 324*X*Z^2 + 156*Z^3,
    414*X^4 + 1008*X^3*Z + 1332*X^2*Z^2 + 1008*X*Z^3 + 414*Z^4,
    882*X^5 + 2394*X^4*Z + 3780*X^3*Z^2 + 3780*X^2*Z^3 + 2394*X*Z^4 + 882*Z^5,
    1554*X^6 + 4536*X^5*Z + 8190*X^4*Z^2 + 9744*X^3*Z^3 + 8190*X^2*Z^4 + 4536*X*Z^5 + 1554*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep9 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 9) 12 (nj9 X Z) := by
  refine nstep (n := 8) hx hz (nstep8 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj9,nj8,Jet.step] <;> ring

def nj10 (X Z : R) : Jet R :=
  ⟨10*X + 10*Z,
    55*X^2 + 90*X*Z + 55*Z^2,
    210*X^3 + 450*X^2*Z + 450*X*Z^2 + 210*Z^3,
    615*X^4 + 1560*X^3*Z + 2070*X^2*Z^2 + 1560*X*Z^3 + 615*Z^4,
    1452*X^5 + 4140*X^4*Z + 6600*X^3*Z^2 + 6600*X^2*Z^3 + 4140*X*Z^4 + 1452*Z^5,
    2850*X^6 + 8820*X^5*Z + 16110*X^4*Z^2 + 19320*X^3*Z^3 + 16110*X^2*Z^4 + 8820*X*Z^5 + 2850*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep10 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 10) 14 (nj10 X Z) := by
  refine nstep (n := 9) hx hz (nstep9 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj10,nj9,Jet.step] <;> ring

def nj11 (X Z : R) : Jet R :=
  ⟨11*X + 11*Z,
    66*X^2 + 110*X*Z + 66*Z^2,
    275*X^3 + 605*X^2*Z + 605*X*Z^2 + 275*Z^3,
    880*X^4 + 2310*X^3*Z + 3080*X^2*Z^2 + 2310*X*Z^3 + 880*Z^4,
    2277*X^5 + 6765*X^4*Z + 10890*X^3*Z^2 + 10890*X^2*Z^3 + 6765*X*Z^4 + 2277*Z^5,
    4917*X^6 + 15972*X^5*Z + 29535*X^4*Z^2 + 35640*X^3*Z^3 + 29535*X^2*Z^4 + 15972*X*Z^5 + 4917*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep11 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 11) 16 (nj11 X Z) := by
  refine nstep (n := 10) hx hz (nstep10 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj11,nj10,Jet.step] <;> ring

end
end OctonionRank.RankTwenty.Initial
