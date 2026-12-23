module

public import OctonionRank.RankTwenty.FlagRelative

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

/-- The coefficients below the leading term of a monic homogeneous
polynomial, truncated after six steps. All terms of higher base degree
drop out after applying the test. -/
@[ext] structure Jet (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

namespace Jet
variable {v w : Jet R} {x y z D r : R}

def core (v : Jet R) (D : R) :=
  D^6 + v.a*D^5 + v.b*D^4 + v.c*D^3 + v.d*D^2 + v.e*D + v.f

def step (v : Jet R) (x y z : R) : Jet R :=
  ⟨v.a+x, v.b+v.a*x+y, v.c+v.b*x+v.a*y+z, v.d+v.c*x+v.b*y+v.a*z,
    v.e+v.d*x+v.c*y+v.b*z, v.f+v.e*x+v.d*y+v.c*z⟩

structure Weighted (J : Ideal R) (v : Jet R) : Prop where
  a : v.a ∈ J
  b : v.b ∈ J^2
  c : v.c ∈ J^3
  d : v.d ∈ J^4
  e : v.e ∈ J^5
  f : v.f ∈ J^6

def Trunc (J : Ideal R) (D r : R) (n : ℕ) (v : Jet R) :=
  v.Weighted J ∧ r - D^n*v.core D ∈ J^7

theorem Weighted.step (h : v.Weighted J) (hx : x ∈ J) (hy : y ∈ J^2) (hz : z ∈ J^3) :
    (v.step x y z).Weighted J := by
  have h₁ : v.a ∈ J^1 := by simpa using h.a
  have h₂ : x ∈ J^1 := by simpa
  refine ⟨J.add_mem h.a hx,?_,?_,?_,?_,?_⟩
  · exact (J^2).add_mem ((J^2).add_mem h.b (power_mul h₁ h₂)) hy
  · exact (J^3).add_mem ((J^3).add_mem ((J^3).add_mem h.c
      (power_mul h.b h₂)) (power_mul h₁ hy)) hz
  · exact (J^4).add_mem ((J^4).add_mem ((J^4).add_mem h.d
      (power_mul h.c h₂)) (power_mul h.b hy)) (power_mul h₁ hz)
  · exact (J^5).add_mem ((J^5).add_mem ((J^5).add_mem h.e
      (power_mul h.d h₂)) (power_mul h.c hy)) (power_mul h.b hz)
  exact (J^6).add_mem ((J^6).add_mem ((J^6).add_mem h.f
    (power_mul h.e h₂)) (power_mul h.d hy)) (power_mul h.c hz)

theorem Weighted.err₁ (h : v.Weighted J) (hx : x ∈ J) : v.f*x ∈ J^7 := by
  rw [mul_comm]
  exact orderStep hx h.f

theorem Weighted.err₂ (h : v.Weighted J) (hy : y ∈ J^2) (D : R) :
    (v.e*D+v.f)*y ∈ J^7 := by
  have hh : v.e*D+v.f ∈ J^5 := (J^5).add_mem ((J^5).mul_mem_right D h.e)
    (Ideal.pow_le_pow_right (by decide : 5 ≤ 6) h.f)
  exact power_mul hh hy

theorem Weighted.err₃ (h : v.Weighted J) (hz : z ∈ J^3) (D : R) :
    (v.d*D^2+v.e*D+v.f)*z ∈ J^7 := by
  have hh : v.d*D^2+v.e*D+v.f ∈ J^4 :=
    (J^4).add_mem ((J^4).add_mem ((J^4).mul_mem_right _ h.d)
      ((J^4).mul_mem_right _ (Ideal.pow_le_pow_right (by decide : 4 ≤ 5) h.e)))
      (Ideal.pow_le_pow_right (by decide : 4 ≤ 6) h.f)
  exact power_mul hh hz

theorem Trunc.quadratic (h : Trunc J D r n v) (hx : x ∈ J) (hy : y ∈ J^2)
    (he : v.step x y 0 = w) :
    Trunc J D (r*(D^2+x*D+y)) (n+2) w := by
  subst w
  refine ⟨h.1.step hx hy (Submodule.zero_mem _),?_⟩
  have hh := (J^7).add_mem ((J^7).mul_mem_right (D^2+x*D+y) h.2)
    ((J^7).mul_mem_left (D^n) ((J^7).add_mem ((J^7).mul_mem_right D (h.1.err₁ hx)) (h.1.err₂ hy D)))
  convert hh using 1
  simp only [core,step,pow_add]
  ring

theorem Trunc.cubic (h : Trunc J D r n v) (hx : x ∈ J) (hy : y ∈ J^2)
    (hz : z ∈ J^3) (he : v.step x y z = w) :
    Trunc J D (r*(D^3+x*D^2+y*D+z)) (n+3) w := by
  subst w
  refine ⟨h.1.step hx hy hz,?_⟩
  have hh := (J^7).add_mem ((J^7).mul_mem_right (D^3+x*D^2+y*D+z) h.2)
    ((J^7).mul_mem_left (D^n) ((J^7).add_mem
      ((J^7).add_mem ((J^7).mul_mem_right (D^2) (h.1.err₁ hx))
        ((J^7).mul_mem_right D (h.1.err₂ hy D))) (h.1.err₃ hz D)))
  convert hh using 1
  simp only [core,step,pow_add]
  ring

end Jet

end
end OctonionRank.RankTwenty.Initial
