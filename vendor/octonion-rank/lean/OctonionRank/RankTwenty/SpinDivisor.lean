module

public import OctonionRank.RankTwenty.SpinTest

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {x z u v w t e : Rˣ} {X Z U V W D : Grade I}

variable {A : Grade I}

/-- Coordinates on the positive side and inverse coordinate weights on
the negative side. Inverting the latter makes all factors monic. -/
def triple (u v w : Rˣ) := loss u * loss v * loss w

def varProduct (x z u v w t : Rˣ) :=
  triple (t*(u/x)) (t*(v/x)) (t*(w/x)) *
  triple (t*(u*u/z)) (t*(v*v/z)) (t*(w*w/z)) *
  triple (t*(x/u)) (t*(x/v)) (t*(x/w)) *
  triple (t*(x*z/u)) (t*(x*z/v)) (t*(x*z/w)) ^ 8

theorem lead_triple (hu : Lead I 1 (loss u) U) (hv : Lead I 1 (loss v) V)
    (hw : Lead I 1 (loss w) W) : Lead I 3 (triple u v w) (U*V*W) :=
  (hu.mul hv).mul hw

theorem lead_double (hu : Lead I 1 (loss u) U) : Lead I 1 (loss (u*u)) (2*U) := by
  rw [two_mul U]
  exact loss_mul hu hu

namespace Lines
variable (f : Lines I x z u v w X Z U V W)
include f

theorem variables_lead (p : Roots X Z A U V W) (hd : Lead I 1 (loss t) D) :
    Lead I 33 (varProduct x z u v w t) (divisor X Z (U*V*W) D) := by
  have h₁ := lead_triple (loss_mul hd (loss_div f.u f.x))
    (loss_mul hd (loss_div f.v f.x)) (loss_mul hd (loss_div f.w f.x))
  have h₂ := lead_triple (loss_mul hd (loss_div (lead_double f.u) f.z))
    (loss_mul hd (loss_div (lead_double f.v) f.z)) (loss_mul hd (loss_div (lead_double f.w) f.z))
  have h₃ := lead_triple (loss_mul hd (loss_div f.x f.u))
    (loss_mul hd (loss_div f.x f.v)) (loss_mul hd (loss_div f.x f.w))
  have h := loss_mul f.x f.z
  have h₄ := lead_triple (loss_mul hd (loss_div h f.u))
    (loss_mul hd (loss_div h f.v)) (loss_mul hd (loss_div h f.w))
  rw [p.divA] at h₁
  rw [p.divB] at h₂
  rw [p.divC] at h₃
  rw [p.divD] at h₄
  exact ((h₁.mul h₂).mul h₃).mul (h₄.pow 8)

theorem top_lead : Lead I 12 (topBase (loss x) (loss z) (loss u) (loss v)) (topBase X Z U V) :=
  (((f.x.pow 3).mul (f.z.pow 6)).mul (f.u.pow 2)).mul f.v

theorem six_lead [Algebra ℚ R] (p : Roots X Z A U V W) (hd : Lead I 1 (loss t) D) :
    Lead I 44 ((rowTerm u v w t)^19 * symTest x z u v w * relTest u v w)
      ((rowPoly X Z D)^19 * (A-X*Z^2) * rel U V W) :=
  (((f.rowTerm_lead p hd).pow 19).mul (f.symTest_lead p)).mul f.relTest_lead

end Lines

end
end OctonionRank.RankTwenty.Initial
