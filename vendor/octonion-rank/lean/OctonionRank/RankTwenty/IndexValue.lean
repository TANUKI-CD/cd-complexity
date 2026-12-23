module

public import OctonionRank.RankTwenty.IndexTestExpansion

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


variable {H : R →ₗ[ℚ] ℚ}

theorem Kills.zero_left {q : R} (h : Kills I T n) (hq : q ∈ I^n) : q ∈ annih I T 0 :=
  h.power (le_refl n) hq

theorem cubic_test_eq (c : Characters X Z D T H)
    (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) (h : Kills I T 4) :
    testNumer X Z D - target X Z D ∈ annih I T 0 := by
  have ha := h.zero_left (test_expansion hx hz hd)
  have hb := c.two I
  have hh := annih_drop_one (n := 0) (quad_cubic c hx hz hd h) (I.add_mem hd hz)
  rw [mul_comm] at hh
  have hc := (annih I T 0).mul_mem_left 4 hh
  apply cancel_ideal 4 (by decide)
  norm_num
  rw [show 4*(testNumer X Z D - target X Z D) =
      (4*testNumer X Z D + polynomialTwo X Z D + 4*((D+Z)*quad X Z D) -
        4*target X Z D) - polynomialTwo X Z D - 4*((D+Z)*quad X Z D) by ring]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ ha hb) hc

theorem cubic_test_product (c : Characters X Z D T H)
    (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) (h : Kills I T 4) (r : R) :
    test X Z T H (denom X Z D * r) = T (target X Z D * r) := by
  rw [testNumer_eq c]
  have := mem_annih.mp (cubic_test_eq c hx hz hd h) r (by simp)
  rwa [sub_mul,map_sub,sub_eq_zero] at this

theorem cubic_test_vanish (c : Characters X Z D T H)
    (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) (h : Kills I T 4)
    (hh : ∃ k, Kills I H k) : Kills I (test X Z T H) 1 := by
  apply Kills.remove_unit _ (denom_order hx hz hd)
  · intro r hr
    rw [cubic_test_product c hx hz hd h]
    exact h _ (power_mul (target_order hx hz hd) hr)
  obtain ⟨k,hk⟩ := hh
  refine ⟨4+k,?_⟩
  intro r hr
  change H r + T (testLine _ _ * r) = 0
  rw [hk.mono (by omega : k ≤ 4+k) r hr,
    h.mono (by omega : 4 ≤ 4+k) _ ((I^(4+k)).mul_mem_left _ hr),add_zero]

theorem Kills.translate (h : Kills I T 1) (hx : x-1 ∈ I) : T x = T 1 :=
  sub_eq_zero.mp (by rw [← map_sub]; exact h _ (by simpa))

theorem cubic_test_double (c : Characters X Z D T H)
    (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) (h : Kills I T 4)
    (hh : ∃ k, Kills I H k) : 2*test X Z T H 1 = T (target X Z D) := by
  have hv := cubic_test_vanish c hx hz hd h hh
  have he := hv (denom X Z D - 2) (by simpa using denom_order hx hz hd)
  rw [map_sub,sub_eq_zero] at he
  have := cubic_test_product c hx hz hd h 1
  rw [mul_one,mul_one,he] at this
  rw [← this,show (2:R)=1+1 by ring,map_add,two_mul]

end
end OctonionRank.RankTwenty.Numerical
