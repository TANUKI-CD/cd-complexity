module

public import OctonionRank.RankTwenty.IndexDrop

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


theorem power_raise (hi : I ≤ Ideal.span {X,Z,D})
    (hz : Z ∈ I) (hd : D ∈ annih I T (n+k)) (hu : X+Z ∈ annih I T (n+k))
    (h : Z^(k+1) ∈ annih I T n) : Z^k ∈ annih I T (n+1) := by
  rw [pow_succ] at h
  have hb := mono_pow hz k
  apply annih_up hi _ h
  · rw [mul_comm]
    exact annih_drop hd hb
  · rw [show Z^k*X = (X+Z)*Z^k - Z^k*Z by ring]
    exact Submodule.sub_mem _ (annih_drop hu hb) h

theorem quartic_bound (hi : I ≤ Ideal.span {X,Z,D}) (hz : Z ∈ I)
    (hd : D ∈ annih I T (n+3)) (hu : X+Z ∈ annih I T (n+3))
    (hc : Z^4 ∈ annih I T n) : Kills I T (n+4) := by
  have h₃ := power_raise (k := 3) hi hz hd hu hc
  have h₂ := power_raise (k := 2) hi hz hd hu h₃
  have h₁ := power_raise (k := 1) hi hz hd hu h₂
  have h₀ := power_raise (k := 0) hi hz hd hu h₁
  intro a ha
  simpa using mem_annih.mp h₀ _ ha

/-- It suffices to check the quartic on the remaining line and to
control the terms discarded at the preceding quadratic step. -/
theorem Turn.cubic {σ : R →+* R} (g : Turn I X Z D σ)
    (hi : I ≤ Ideal.span {X,Z,D}) (e : ∀ r ∈ I^4, T r + T (x * σ r) = 0)
    (hx : x - 1 ∈ I) (hlim : ∃ k, Kills I T k)
    (eq₂ : quad X Z D ∈ annih I T 0 ⊔ I^3)
    (eq₄ : Z^4 ∈ annih I T 0 ⊔ I^5 ⊔ Ideal.span {D,X+Z} * I^3) :
    Kills I T 4 := by
  obtain ⟨m,hm⟩ := hlim
  have hh : Kills I T (m+4) := hm.mono (by omega)
  clear hm
  induction m with
  | zero => exact hh
  | succ n ih =>
    apply ih
    have ha : quad X Z D ∈ annih I T (n+2) :=
      (sup_le (annih_mono (by omega)) (hh.power (by omega))) eq₂
    obtain ⟨hd,hu⟩ := (g.quadratics hh e hx ha).lines hi g.x g.z g.d
    have hs : Ideal.span {D,X+Z} ≤ annih I T (n+3) := by
      rw [Ideal.span_le]
      intro r hr
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact hd
      exact hu
    have hc : Z^4 ∈ annih I T n := by
      refine (sup_le (sup_le (annih_mono (by omega)) (hh.power (by omega)))
        (Ideal.mul_le.mpr ?_)) eq₄
      exact fun _ he _ ht => annih_drop (hs he) ht
    exact quartic_bound hi g.z hd hu hc

end
end OctonionRank.RankTwenty.Numerical
