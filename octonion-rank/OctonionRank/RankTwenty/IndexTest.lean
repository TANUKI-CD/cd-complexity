module

public import OctonionRank.RankTwenty.IndexCubic

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


/-- Add to the rank-four kernel an integral combination of line
twists representing the symmetric test in order three. -/
def testLine (X Z : R) := -1-4*(1-Z)+(1-Z)^2+Z^3-X*Z^2

def test (X Z : R) (T H : R →ₗ[ℚ] ℚ) : R →ₗ[ℚ] ℚ where
  toFun r := H r + T (testLine X Z * r)
  map_add' a b := by simp only [map_add,mul_add]; ring
  map_smul' c a := by simp only [RingHom.id_apply,mul_smul_comm,map_smul,smul_add]

def target (X Z D : R) := Z^3-2*X*Z^2-2*D*X^2-6*D^2*X-7*D^3
def sumTest (X Z D : R) := Z^2*(Z-2*X-3*D)

def testNumer (X Z D : R) := numer X Z D + denom X Z D * testLine X Z

omit [Algebra ℚ R] in
theorem target_order (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) :
    target X Z D ∈ I^3 := by
  have he (a b : R) (ha : a ∈ I) (hb : b ∈ I) : a*b^2 ∈ I^3 :=
    orderStep ha (mono_pow hb 2)
  unfold target
  rw [mul_assoc 2 X,mul_assoc 2 D,show 6*D^2*X = 6*(X*D^2) by ring]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.sub_mem _ (mono_pow hz 3) (Ideal.mul_mem_left _ _ (he _ _ hx hz)))
      (Ideal.mul_mem_left _ _ (he _ _ hd hx))) (Ideal.mul_mem_left _ _ (he _ _ hx hd)))
        (Ideal.mul_mem_left _ _ (mono_pow hd 3))

theorem testNumer_eq {H : R →ₗ[ℚ] ℚ} (c : Characters X Z D T H) (r : R) :
    test X Z T H (denom X Z D*r) = T (testNumer X Z D*r) := by
  change H _ + T _ = T _
  rw [c.match_eq,testNumer,add_mul,map_add,mul_assoc,mul_left_comm]

theorem Kills.remove_unit (h : ∃ k, Kills I T k)
    (ha : x-2 ∈ I) (e : ∀ r ∈ I^n, T (x*r) = 0) : Kills I T n := by
  obtain ⟨m,hm⟩ := h
  have hh : Kills I T (n+m) := hm.mono (by omega)
  clear hm
  induction m with
  | zero => exact hh
  | succ k ih =>
    apply ih
    intro r hr
    have ht := hh ((x-2)*r) (by
      rw [show n+k.succ = 1+(n+k) by omega]
      exact power_mul (by simpa) hr)
    rw [sub_mul,map_sub,e r (Ideal.pow_le_pow_right (by omega : n ≤ n+k) hr),
      two_mul,map_add] at ht
    linarith

omit [Algebra ℚ R] in
theorem denom_order (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) :
    denom X Z D - 2 ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [denom]
  simp only [map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx,Ideal.Quotient.eq_zero_iff_mem.mpr hz,
    Ideal.Quotient.eq_zero_iff_mem.mpr hd]
  ring

end
end OctonionRank.RankTwenty.Numerical
