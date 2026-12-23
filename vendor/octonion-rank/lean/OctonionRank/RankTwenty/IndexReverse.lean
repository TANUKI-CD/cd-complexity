module

public import OctonionRank.RankTwenty.IndexValue

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


variable {H : R →ₗ[ℚ] ℚ} {Y u v : R}

def oppositeLine (Y Z : R) :=
  (1-Z)*(1-Y)*(8*(1-Z) + testLine Z Y)+(1-Y)^2-(1-Z)^2

def opposite (Y Z : R) (T H : R →ₗ[ℚ] ℚ) (v : R) :=
  T (oppositeLine Y Z*v) - H ((1-Z)*(1-Y)*(1-Z)*v)

omit [Algebra ℚ R] in
theorem unit_sub_mem (ha : x-1 ∈ I) (hb : z-1 ∈ I) : x*z-1 ∈ I := by
  rw [show x*z-1 = x*(z-1)+(x-1) by ring]
  exact I.add_mem (I.mul_mem_left x hb) ha

omit [Algebra ℚ R] in
theorem line_unit (ha : x ∈ I) : 1-x-1 ∈ I := by simpa using I.neg_mem ha

omit [Algebra ℚ R] in
theorem reverse_error (hx : X ∈ I) (hy : Y ∈ I) (hz : Z ∈ I) :
    oppositeLine Y Z + testLine X Z * ((1-Z)*(1-Y)*(1-Z)) -
      (1-Z)*(1-Y)*Z^2*(Z-X-Y) ∈ I^4 := by
  have ha : (Y-Z)*(Y^3*Z-Y^3+Y*Z^3-Z^3) ∈ I^4 := by
    apply orderStep (I.sub_mem hy hz)
    exact Submodule.sub_mem _ (Ideal.add_mem _
      (Submodule.sub_mem _ (Ideal.mul_mem_right _ _ (mono_pow hy 3)) (mono_pow hy 3))
      (Ideal.mul_mem_left _ _ (mono_pow hz 3))) (mono_pow hz 3)
  have hb : (1-Z)*(1-Y)*(Z^3*(X-Z)) ∈ I^4 := by
    apply Ideal.mul_mem_left
    rw [mul_comm]
    exact orderStep (I.sub_mem hx hz) (mono_pow hz 3)
  convert (I^4).add_mem ha hb using 1
  unfold oppositeLine testLine
  ring

omit [Algebra ℚ R] in
theorem reverse_total (hx : X ∈ I) (hy : Y ∈ I) (hz : Z ∈ I)
    (he : Y - (X+3*D) ∈ I^2) (hv : v-1 ∈ I) :
    oppositeLine Y Z*v + testLine X Z*((1-Z)*(1-Y)*(1-Z)*v) - sumTest X Z D ∈ I^4 := by
  have h₁ := Ideal.mul_mem_right v _ (reverse_error hx hy hz)
  have h₂ : ((1-Z)*(1-Y)*v-1)* (Z^2*(Z-X-Y)) ∈ I^4 := by
    apply orderStep (unit_sub_mem (unit_sub_mem (line_unit hz) (line_unit hy)) hv)
    rw [mul_comm]
    exact orderStep (I.sub_mem (I.sub_mem hz hx) hy) (mono_pow hz 2)
  have h₃ := power_mul (mono_pow hz 2) he
  convert (I^4).sub_mem ((I^4).add_mem h₁ h₂) h₃ using 1
  unfold sumTest
  ring

theorem reverse_eq (hx : X ∈ I) (hy : Y ∈ I) (hz : Z ∈ I)
    (he : Y - (X+3*D) ∈ I^2) (hu : u-1 ∈ I) (hv : v-1 ∈ I)
    (ht : Kills I T 4) (hg : Kills I (test X Z T H) 1) :
    test X Z T H u + opposite Y Z T H v = T (sumTest X Z D) := by
  have hh := ht _ (reverse_total hx hy hz he hv)
  rw [map_sub,map_add,sub_eq_zero] at hh
  rw [hg.translate hu,← hg.translate
    (unit_sub_mem (unit_sub_mem (unit_sub_mem (line_unit hz) (line_unit hy))
      (line_unit hz)) hv),← hh,opposite]
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk]
  ring

end
end OctonionRank.RankTwenty.Numerical
