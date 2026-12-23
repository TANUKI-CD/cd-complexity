module

public import OctonionRank.RankTwenty.IndexRotation

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


variable {σ : R →+* R}

structure Quadratics (J : Ideal R) (X Z D : R) : Prop where
  sq : X^2 - Z^2 ∈ J
  cross : 2*X*Z + 2*Z^2 - 3*D^2 ∈ J
  first : 2*D*X + 3*D^2 ∈ J
  second : D*Z ∈ J

theorem orbit (q₀ : quad X Z D = 0)
    (q₁ : quad Z (X+3*D) (-X-Z-2*D) = 0)
    (q₂ : quad (X+3*D) (Z+3*(-X-Z-2*D)) (D+X+Z) = 0)
    (q₃ : quad (Z+3*(-X-Z-2*D)) (X+3*D+3*(D+X+Z)) D = 0) :
    X^2 - Z^2 = 0 ∧ 2*X*Z + 2*Z^2 - 3*D^2 = 0 ∧
    2*D*X + 3*D^2 = 0 ∧ D*Z = 0 := by
  unfold quad at *
  refine ⟨?_,?_,?_,?_⟩
  · apply cancel_nat 12 (by decide)
    norm_num
    linear_combination -13*q₀ + 13*q₁ - 5*q₂ + 8*q₃
  · apply cancel_nat 12 (by decide)
    norm_num
    linear_combination 19*q₀ - 16*q₁ + 8*q₂ - 5*q₃
  · apply cancel_nat 12 (by decide)
    norm_num
    linear_combination 7*q₀ - q₃
  · apply cancel_nat 12 (by decide)
    norm_num
    linear_combination -5*q₀ - q₃

theorem Turn.quadratics (g : Turn I X Z D σ) (h : Kills I T (n+5))
    (e : ∀ r ∈ I^4, T r + T (x * σ r) = 0) (hx : x - 1 ∈ I)
    (ht : quad X Z D ∈ annih I T (n+2)) :
    Quadratics (annih I T (n+2)) X Z D := by
  have h₁ := g.move h e hx ht
  have h₂ := g.next.move h e hx h₁
  have h₃ := g.next.next.move h e hx h₂
  rw [show -Z - (X+3*D) - 2 * (-X-Z-2*D) = D+X+Z by ring] at h₂ h₃
  rw [show -(X+3*D) - (Z+3*(-X-Z-2*D)) - 2*(D+X+Z) = D by ring] at h₃
  let J := annih I T (n+2)
  let f := Ideal.Quotient.mk J
  have eqs : ∀ a : R, a ∈ J ↔ f a = 0 := fun _ => Ideal.Quotient.eq_zero_iff_mem.symm
  rw [eqs] at ht h₁ h₂ h₃
  simp only [quad,map_add,map_sub,map_mul,map_neg,map_ofNat] at ht h₁ h₂ h₃
  obtain ⟨e₁,e₂,e₃,e₄⟩ := orbit (X := f X) (Z := f Z) (D := f D) ht h₁ h₂ h₃
  constructor <;> rw [eqs] <;>
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat] <;> assumption

end
end OctonionRank.RankTwenty.Numerical
