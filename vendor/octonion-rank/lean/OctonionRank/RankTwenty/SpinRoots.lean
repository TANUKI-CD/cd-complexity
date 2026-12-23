module

public import OctonionRank.RankTwenty.FlagResidue

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {x z u v w t e : Rˣ} {X Z U V W D : Grade I}

def loss (u : Rˣ) : R := 1-(u:R)
def tracePair (u : Rˣ) : R := ↑u + ↑(u⁻¹)
def defect (u : Rˣ) : R := loss u * loss u⁻¹

theorem defect_eq (u : Rˣ) : defect u = 2 - tracePair u := by
  unfold defect tracePair loss
  rw [sub_mul,one_mul,mul_sub,mul_one,Units.mul_inv]
  ring

theorem complement (u : Rˣ) : (4-defect u)*(u:R) = (1+(u:R))^2 := by
  rw [defect_eq,tracePair]
  linear_combination u.inv_mul

def sum2 (a b c d : R) := a*b+a*c+a*d+b*c+b*d+c*d
def sum3 (a b c d : R) := a*b*c+a*b*d+a*c*d+b*c*d

/-- Three standard representations of dimension eight and the exterior
square of the first. The 4th line in the first space is e = z/x. -/
structure Spin (z u v w e : Rˣ) : Prop where
  det : u*v*w*e = z^2
  first : tracePair u + tracePair v + tracePair w + tracePair e = 8
  alt : sum2 (tracePair u) (tracePair v) (tracePair w) (tracePair e) = 24
  second : (u:R) + v + w + e + sum3 (u:R) v w e = 8*(z:R)
  third : sum2 (u:R) v w e = 8*(z:R)-1-(z:R)^2

namespace Spin
variable (p : Spin z u v w e)
include p

theorem det_eq : (u:R)*v*w*e = (z:R)^2 := by
  simpa using congrArg Units.val p.det

theorem product : loss u * loss v * loss w * loss e = 0 := by
  have hb := p.second
  have hc := p.third
  unfold loss
  unfold sum2 at hc
  unfold sum3 at hb
  linear_combination p.det_eq + hc - hb

theorem plus : (1+(u:R))*(1+(v:R))*(1+(w:R))*(1+(e:R)) = 16*(z:R) := by
  have hb := p.second
  have hc := p.third
  unfold sum2 at hc
  unfold sum3 at hb
  linear_combination p.det_eq + hc + hb

theorem prod4 : (4-defect u)*(4-defect v)*(4-defect w)*(4-defect e) = 256 := by
  apply (z^2).isUnit.mul_left_inj.mp
  rw [← p.det]
  simp only [Units.val_mul]
  rw [show (4-defect u)*(4-defect v)*(4-defect w)*(4-defect e)*((u:R)*v*w*e) =
      ((4-defect u)*↑u)*((4-defect v)*↑v)*((4-defect w)*↑w)*((4-defect e)*↑e) by ring,
    complement,complement,complement,complement,← mul_pow,← mul_pow,← mul_pow,p.plus,p.det_eq]
  ring

theorem two : defect u + defect v + defect w + defect e = 0 := by
  simp only [defect_eq]
  linear_combination -p.first

theorem four : sum2 (defect u) (defect v) (defect w) (defect e) = 0 := by
  have ha := p.alt
  simp only [defect_eq,sum2] at ha ⊢
  linear_combination ha - 6*p.first

theorem eight : defect u * defect v * defect w * defect e = 0 := by
  rw [defect,defect,defect,defect,
    show (loss u * loss u⁻¹)*(loss v * loss v⁻¹)*(loss w * loss w⁻¹)*(loss e * loss e⁻¹) =
      (loss u * loss v * loss w * loss e) *
      (loss u⁻¹ * loss v⁻¹ * loss w⁻¹ * loss e⁻¹) by ring,p.product,zero_mul]

theorem six [Algebra ℚ R] : sum3 (defect u) (defect v) (defect w) (defect e) = 0 := by
  have h := p.four
  unfold sum2 at h
  unfold sum3
  apply cancel_nat 4 (by decide)
  norm_num
  linear_combination -p.prod4 - 64*p.two + 16*h + p.eight

theorem test_exact :
    2*((u:R)+v+w+e -1-4*(z:R)+(z:R)^2) =
      -sum3 (loss u) (loss v) (loss w) (loss e) := by
  have hb := p.second
  have hc := p.third
  unfold sum2 at hc
  unfold sum3 at hb
  unfold sum3 loss
  linear_combination 2*hc - hb

end Spin

end
end OctonionRank.RankTwenty.Initial
