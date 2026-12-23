module

public import OctonionRank.RankTwenty.IndexReverse

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


variable {H : R →ₗ[ℚ] ℚ} {Y u v : R} {σ : R →+* R}

def IntegralValue (q : ℚ) : Prop := ∃ m : ℤ, q = m
def OddValue (q : ℚ) : Prop := ∃ m : ℤ, q = 2*(m:ℚ)+1

theorem three_values (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I)
    (hq : quad X Z D ∈ annih I T 1) :
    T (sumTest X Z D) - T (target X Z D) + 10*T (D*X^2) +
      30*T (D^2*X) + 20*T (D^3) = 0 := by
  have hh : 3*(2*X+3*D+Z) ∈ I := I.mul_mem_left _ (I.add_mem
    (I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hd)) hz)
  have ht := mem_annih.mp hq _ (by simpa using hh : 3*(2*X+3*D+Z) ∈ I^1)
  have he : quad X Z D * (3*(2*X+3*D+Z)) =
      sumTest X Z D - target X Z D + (10:ℚ) • (D*X^2) +
      (30:ℚ) • (D^2*X) + (20:ℚ) • (D^3) := by
    unfold quad sumTest target
    simp only [Algebra.smul_def,map_ofNat]
    ring
  rw [he,map_add,map_add,map_add,map_sub,map_smul,map_smul,map_smul] at ht
  exact ht

theorem even_sum (h : 2*test X Z T H 1 = T (target X Z D))
    (he : T (sumTest X Z D) - T (target X Z D) + 10*T (D*X^2) +
      30*T (D^2*X) + 20*T (D^3) = 0)
    (hi : IntegralValue (test X Z T H 1)) (h₁ : IntegralValue (T (D*X^2)))
    (h₂ : IntegralValue (T (D^2*X))) (h₃ : IntegralValue (T (D^3))) :
    ¬ OddValue (T (sumTest X Z D)) := by
  obtain ⟨m,hm⟩ := hi
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  obtain ⟨c,hc⟩ := h₃
  rintro ⟨q,hq⟩
  have hn : (2:ℚ)*(m:ℚ) - 10*a - 30*b - 20*c = 2*(q:ℚ)+1 := by linarith
  have hi : 2*m - 10*a - 30*b - 20*c = 2*q+1 := by exact_mod_cast hn
  omega

/-- Cyclic summation removes all terms of degree higher than three.
The simultaneous-match contribution may have degree two, since only
the degree-three test must have odd value. All divisions here are in
the Hilbert polynomial, in every field characteristic. -/
theorem obstruction (c : Characters X Z D T H) (g : Turn I X Z D σ)
    (hi : I ≤ Ideal.span {X,Z,D}) (hy : Y ∈ I)
    (hey : Y-(X+3*D) ∈ I^2)
    (e : ∀ r ∈ I^4, T r + T (x * σ r) = 0)
    (hx : x-1 ∈ I) (hu : u-1 ∈ I) (hv : v-1 ∈ I)
    (ht : ∃ k, Kills I T k) (hh : ∃ k, Kills I H k)
    (h₀ : IntegralValue (test X Z T H 1)) (h₁ : IntegralValue (T (D*X^2)))
    (h₂ : IntegralValue (T (D^2*X))) (h₃ : IntegralValue (T (D^3)))
    (ho : OddValue (test X Z T H u + opposite Y Z T H v)) : False := by
  have hc := c.cubic g hi e hx ht
  rw [reverse_eq g.x hy g.z hey hu hv hc (cubic_test_vanish c g.x g.z g.d hc hh)] at ho
  exact even_sum (cubic_test_double c g.x g.z g.d hc hh)
    (three_values g.x g.z g.d (quad_cubic c g.x g.z g.d hc)) h₀ h₁ h₂ h₃ ho

end
end OctonionRank.RankTwenty.Numerical
