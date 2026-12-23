module

public import OctonionRank.RankTwenty.FlagNum11

@[expose] public section
-- Coefficient witnesses for the product of the row and variable factors.
-- All polynomial identities are checked by Lean.
namespace OctonionRank.RankTwenty.Initial
noncomputable section
variable {R : Type*} [CommRing R] {J : Ideal R} {X Z r D : R}
open Jet Numerical


def nj12 (X Z : R) : Jet R :=
  ⟨12*X + 12*Z,
    78*X^2 + 132*X*Z + 78*Z^2,
    352*X^3 + 792*X^2*Z + 792*X*Z^2 + 352*Z^3,
    1221*X^4 + 3300*X^3*Z + 4422*X^2*Z^2 + 3300*X*Z^3 + 1221*Z^4,
    3432*X^5 + 10560*X^4*Z + 17160*X^3*Z^2 + 17160*X^2*Z^3 + 10560*X*Z^4 + 3432*Z^5,
    8074*X^6 + 27324*X^5*Z + 51150*X^4*Z^2 + 62040*X^3*Z^3 + 51150*X^2*Z^4 + 27324*X*Z^5 + 8074*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep12 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 12) 18 (nj12 X Z) := by
  refine nstep (n := 11) hx hz (nstep11 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj12,nj11,Jet.step] <;> ring

def nj13 (X Z : R) : Jet R :=
  ⟨13*X + 13*Z,
    91*X^2 + 156*X*Z + 91*Z^2,
    442*X^3 + 1014*X^2*Z + 1014*X*Z^2 + 442*Z^3,
    1651*X^4 + 4576*X^3*Z + 6162*X^2*Z^2 + 4576*X*Z^3 + 1651*Z^4,
    5005*X^5 + 15873*X^4*Z + 26026*X^3*Z^2 + 26026*X^2*Z^3 + 15873*X*Z^4 + 5005*Z^5,
    12727*X^6 + 44616*X^5*Z + 84513*X^4*Z^2 + 102960*X^3*Z^3 + 84513*X^2*Z^4 + 44616*X*Z^5 + 12727*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep13 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 13) 20 (nj13 X Z) := by
  refine nstep (n := 12) hx hz (nstep12 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj13,nj12,Jet.step] <;> ring

def nj14 (X Z : R) : Jet R :=
  ⟨14*X + 14*Z,
    105*X^2 + 182*X*Z + 105*Z^2,
    546*X^3 + 1274*X^2*Z + 1274*X*Z^2 + 546*Z^3,
    2184*X^4 + 6188*X^3*Z + 8372*X^2*Z^2 + 6188*X*Z^3 + 2184*Z^4,
    7098*X^5 + 23114*X^4*Z + 38220*X^3*Z^2 + 38220*X^2*Z^3 + 23114*X*Z^4 + 7098*Z^5,
    19383*X^6 + 70070*X^5*Z + 134225*X^4*Z^2 + 164164*X^3*Z^3 + 134225*X^2*Z^4 + 70070*X*Z^5 + 19383*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep14 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 14) 22 (nj14 X Z) := by
  refine nstep (n := 13) hx hz (nstep13 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj14,nj13,Jet.step] <;> ring

def nj15 (X Z : R) : Jet R :=
  ⟨15*X + 15*Z,
    120*X^2 + 210*X*Z + 120*Z^2,
    665*X^3 + 1575*X^2*Z + 1575*X*Z^2 + 665*Z^3,
    2835*X^4 + 8190*X^3*Z + 11130*X^2*Z^2 + 8190*X*Z^3 + 2835*Z^4,
    9828*X^5 + 32760*X^4*Z + 54600*X^3*Z^2 + 54600*X^2*Z^3 + 32760*X*Z^4 + 9828*Z^5,
    28665*X^6 + 106470*X^5*Z + 206115*X^4*Z^2 + 252980*X^3*Z^3 + 206115*X^2*Z^4 + 106470*X*Z^5 + 28665*Z^6⟩

set_option maxHeartbeats 1800000 in
theorem nstep15 (hx : X ∈ J) (hz : Z ∈ J) (D : R) :
    Trunc J D (rowPoly X Z D ^ 15) 24 (nj15 X Z) := by
  refine nstep (n := 14) hx hz (nstep14 hx hz D) (by decide) ?_
  apply Jet.ext <;> simp only [nj15,nj14,Jet.step] <;> ring

end
end OctonionRank.RankTwenty.Initial
