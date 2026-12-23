module

public import OctonionRank.RankTwenty.SpinLead

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {x z u v w t e : Rˣ} {X Z U V W D : Grade I}

variable {A : Grade I}

def symTest (x z u v w : Rˣ) :=
  (u:R) + v + w + ↑(z/x) - 1 - 4*↑z + (z:R)^2 + loss z ^ 3 - loss x * loss z ^ 2

def relTest (u v w : Rˣ) := loss (u/v)^2 * loss (v/w)

def rowTerm (u v w t : Rˣ) :=
  (1:R) + ↑(u*v*w*t) + ↑(u*v*w*t*t) - ↑(u*v*t) - ↑(u*w*t) - ↑(v*w*t)

theorem rowTerm_eq (u v w t : Rˣ) :
    rowTerm u v w t =
    loss t ^ 2 + ↑t * ((loss u+loss v+loss w) * loss t) +
    (t:R)^2 * (loss u * loss v + loss u * loss w + loss v * loss w) -
    ((t:R)+(t:R)^2) * (loss u * loss v * loss w) := by
  simp only [rowTerm,loss,Units.val_mul]
  ring

theorem symTest_eq (x z u v w : Rˣ) (s : Spin z u v w (z/x)) :
    2*symTest x z u v w =
    -sum3 (loss u) (loss v) (loss w) (loss (z/x)) +
      2*(loss z^3-loss x*loss z^2) := by
  unfold symTest
  linear_combination s.test_exact

theorem Roots.formula {X Z A U V W : R} (p : Roots X Z A U V W) :
    -sum3 U V W (Z-X) + 2*(Z^3-X*Z^2) = 2*(A-X*Z^2) := by
  unfold sum3
  linear_combination -(Z-X)*p.two - p.three

theorem Lead.unit_mem (h : Lead I 1 (loss t) D) : (t:R)-1 ∈ I := by
  have he : 1-(t:R) ∈ I := by simpa [loss] using h.mem
  simpa using I.neg_mem he

namespace Lines
variable (f : Lines I x z u v w X Z U V W)
include f

theorem symTest_lead [Algebra ℚ R] (p : Roots X Z A U V W) :
    Lead I 3 (symTest x z u v w) (A-X*Z^2) := by
  apply Lead.cancel 2 (by decide)
  have h := (lead_sum3 f.u f.v f.w (loss_div f.z f.x)).neg
  have hh := ((f.z.pow 3).sub (f.x.mul (f.z.pow 2))).scale 2
  have he := h.add hh
  norm_num only [Nat.cast_ofNat] at he ⊢
  rw [symTest_eq _ _ _ _ _ f.spin,← p.formula]
  exact he

theorem relTest_lead : Lead I 3 (relTest u v w) (rel U V W) :=
  ((loss_div f.u f.v).pow 2).mul (loss_div f.v f.w)

theorem rowTerm_lead (p : Roots X Z A U V W) (hd : Lead I 1 (loss t) D) :
    Lead I 2 (rowTerm u v w t) (rowPoly X Z D) := by
  have hu := (hd.unit_mem)
  have hu' : (t:R)^2-1 ∈ I := by
    rw [show (t:R)^2 - 1 = ((t:R)+1)*((t:R)-1) by ring]
    exact I.mul_mem_left _ hu
  have hh := ((((f.u.add f.v).add f.w).mul hd).unit_mul hu)
  have hq := (((f.u.mul f.v).add (f.u.mul f.w)).add (f.v.mul f.w)).unit_mul hu'
  have ht : ((t:R)+(t:R)^2)*(loss u*loss v*loss w) ∈ I^3 :=
    (I^3).mul_mem_left _ (((f.u.mul f.v).mul f.w).mem)
  have hr := (((hd.pow 2).add hh).add hq).sub (lead_deeper (n := 2) ht)
  rw [rowTerm_eq,rowPoly,← p.one,← p.two]
  rwa [sub_zero] at hr

end Lines

end
end OctonionRank.RankTwenty.Initial
