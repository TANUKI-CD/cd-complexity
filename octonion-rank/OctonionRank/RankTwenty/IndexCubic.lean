module

public import OctonionRank.RankTwenty.IndexExpansion

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


variable {H : R →ₗ[ℚ] ℚ} {σ : R →+* R}

namespace Characters
variable (c : Characters X Z D T H) (g : Turn I X Z D σ)
include c g

theorem cubic (hi : I ≤ Ideal.span {X,Z,D}) (e : ∀ r ∈ I^4, T r + T (x * σ r) = 0)
    (hx : x - 1 ∈ I) (hlim : ∃ k, Kills I T k) : Kills I T 4 := by
  apply g.cubic hi e hx hlim
  · apply cancel_ideal 8 (by decide)
    norm_num
    have h : polynomialTwo X Z D ∈ annih I T 0 ⊔ I^3 := Ideal.mem_sup_left (c.two _)
    have h' := quadratic_expansion g.x g.z g.d
    simpa using (annih I T 0 ⊔ I^3).sub_mem h (Ideal.mem_sup_right h')
  · apply cancel_ideal 24 (by decide)
    norm_num
    let J := annih I T 0 ⊔ I^5 ⊔ Ideal.span {D,X+Z} * I^3
    have h : polynomialFour X Z D ∈ J := Ideal.mem_sup_left (Ideal.mem_sup_left (c.four _))
    have hr : polynomialFour X Z D - 24*Z^4 - correction X Z D ∈ J :=
      Ideal.mem_sup_left (Ideal.mem_sup_right (quartic_expansion g.x g.z g.d))
    have hc : correction X Z D ∈ J := Ideal.mem_sup_right (correct_mem g.x g.z g.d)
    simpa using J.sub_mem h (J.add_mem hr hc)

end Characters

theorem quad_cubic (c : Characters X Z D T H)
    (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) (h : Kills I T 4) :
    quad X Z D ∈ annih I T 1 := by
  apply cancel_ideal 8 (by decide)
  norm_num
  have ht : polynomialTwo X Z D ∈ annih I T 1 := annih_mono (by decide) (c.two _)
  simpa using (annih I T 1).sub_mem ht
    (h.power (by decide : 4 ≤ 3+1) (quadratic_expansion hx hz hd))

end
end OctonionRank.RankTwenty.Numerical
