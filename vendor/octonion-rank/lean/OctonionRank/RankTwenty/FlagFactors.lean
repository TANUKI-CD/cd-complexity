module

public import OctonionRank.RankTwenty.FlagJet

@[expose] public section
-- Coefficient witnesses for the product of the row and variable factors.
-- All polynomial identities are checked by Lean.
namespace OctonionRank.RankTwenty.Initial
noncomputable section
variable {R : Type*} [CommRing R] {J : Ideal R} {X Z r D : R}
open Jet Numerical

def quotientFive (X Z r D : R) :=
  D^5+(X + 4*Z)*D^4+(8*X^2 + 3*X*Z + 14*Z^2)*D^3+(3*X^3 + 19*X^2*Z + 8*X*Z^2 + 25*Z^3)*D^2+
    (-4*r*X - 22*r*Z + 28*X^4 + 13*X^3*Z + 65*X^2*Z^2 + 18*X*Z^3 + 47*Z^4)*D+(12*r*X^2 + 10*r*X*Z - 56*r*Z^2 - 13*X^5 + 31*X^4*Z + X^3*Z^2 + 63*X^2*Z^3 + 17*X*Z^4 + 46*Z^5)

def sixth (X Z r : R) := 37*r^2 - 90*r*X^3 - 82*r*X^2*Z - 64*r*X*Z^2 - 174*r*Z^3 + 80*X^6 + 23*X^5*Z + 223*X^4*Z^2 + 43*X^3*Z^3 + 211*X^2*Z^4 + 35*X*Z^5 + 80*Z^6

def cubicA (X Z r D : R) := (D^3+(-2*X + Z)*D^2+(2*X^2 - 2*X*Z + Z^2)*D+(r - X^3 + X^2*Z - X*Z^2))

def cubicB (X Z r D : R) := (D^3+(2*X - Z)*D^2+(4*X^2 - 4*X*Z + 3*Z^2)*D+(8*r - 4*X^2*Z + 2*X*Z^2 - 3*Z^3))

def cubicC (X Z r D : R) := (D^3+(2*X - Z)*D^2+(2*X^2 - 2*X*Z + Z^2)*D+(-r + X^3 - X^2*Z + X*Z^2))

def cubicD (X Z r D : R) := (D^3+(2*X + 2*Z)*D^2+(2*X^2 + 2*X*Z + 2*Z^2)*D+(-r + X^3 + X^2*Z + X*Z^2 + Z^3))

def divisor (X Z r D : R) := cubicA X Z r D * cubicB X Z r D * cubicC X Z r D *
  cubicD X Z r D ^ 8
def rowPoly (X Z D : R) := D^2+(X+Z)*D+(X^2+Z^2)

end
end OctonionRank.RankTwenty.Initial
