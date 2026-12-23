module

public import OctonionRank.RankTwenty.IndexDegree

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


def quad (X Z D : R) := D * (2*X + 3*D - Z)

structure Turn (I : Ideal R) (X Z D : R) (σ : R →+* R) : Prop where
  onto : Function.Surjective σ
  stable : Ideal.map σ I = I
  x : X ∈ I
  z : Z ∈ I
  d : D ∈ I
  fst : σ X - Z ∈ I^2
  snd : σ Z - (X + 3*D) ∈ I^2
  third : σ D - (-X-Z-2*D) ∈ I^2

variable {σ : R →+* R}

namespace Turn
variable (g : Turn I X Z D σ)
include g

omit [Algebra ℚ R] in
theorem mem (h : x ∈ I ^ n) : σ x ∈ I ^ n := by
  have e : Ideal.map σ (I^n) = I^n := by rw [Ideal.map_pow, g.stable]
  exact e ▸ (Ideal.mem_map_of_mem σ h)

omit [Algebra ℚ R] in
theorem mem_one (h : x ∈ I) : σ x ∈ I := by
  simpa using g.mem (n := 1) (x := x) (by simpa)

omit [Algebra ℚ R] in
theorem lift (h : x ∈ I ^ n) : ∃ r ∈ I ^ n, σ r = x := by
  apply (Ideal.mem_map_iff_of_surjective σ g.onto).mp
  rwa [Ideal.map_pow,g.stable]

theorem carry (h : Kills I T (n+5))
    (e : ∀ r ∈ I^4, T r + T (x * σ r) = 0) (hx : x - 1 ∈ I)
    {q : R} (hq : q ∈ I^2) (ht : q ∈ annih I T (n+2)) :
    σ q ∈ annih I T (n+2) := by
  apply mem_annih.mpr
  intro s hs
  obtain ⟨r,hr,rfl⟩ := g.lift hs
  have hu : q*r ∈ I^(n+4) := by
    rw [show n+4 = 2+(n+2) by omega]
    exact power_mul hq hr
  have hh := e _ (Ideal.pow_le_pow_right (by omega : 4 ≤ n+4) hu)
  have hh' := h ((x-1)*σ (q*r)) (by
    rw [show n+5 = 1+(n+4) by omega]
    exact power_mul (by simpa) (g.mem hu))
  rw [mem_annih.mp ht r hr,zero_add] at hh
  rw [sub_mul,one_mul,map_sub,hh,zero_sub,neg_eq_zero,map_mul] at hh'
  exact hh'

omit [Algebra ℚ R] in
theorem mul_congr {a b a' b' : R} (ha : a ∈ I) (hb : b' ∈ I)
    (ea : σ a - a' ∈ I^2) (eb : σ b - b' ∈ I^2) :
    σ (a*b) - a'*b' ∈ I^3 := by
  rw [map_mul, show σ a * σ b - a' * b' =
    (σ a-a')*b' + σ a*(σ b-b') by ring]
  apply Ideal.add_mem
  · exact power_mul (n := 2) (k := 1) ea (by simpa)
  · exact power_mul (n := 1) (k := 2) (by simpa using g.mem_one ha) eb

omit [Algebra ℚ R] in
theorem next : Turn I Z (X+3*D) (-X-Z-2*D) σ := by
  refine ⟨g.onto,g.stable,g.z,I.add_mem g.x (I.mul_mem_left _ g.d),
    I.sub_mem (I.sub_mem (I.neg_mem g.x) g.z) (I.mul_mem_left _ g.d),g.snd,?_,?_⟩
  · simp only [map_add,map_mul,map_ofNat]
    rw [show σ X + 3 * σ D - (Z + 3 * (-X-Z-2*D)) =
        σ X - Z + 3*(σ D - (-X-Z-2*D)) by ring]
    exact Ideal.add_mem _ g.fst (Ideal.mul_mem_left _ _ g.third)
  · simp only [map_sub,map_neg,map_mul,map_ofNat]
    rw [show -σ X - σ Z - 2 * σ D - (-Z-(X+3*D)-2*(-X-Z-2*D)) =
        -(σ X - Z) - (σ Z - (X + 3*D)) - 2*(σ D - (-X-Z-2*D)) by ring]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ g.fst) g.snd)
      (Ideal.mul_mem_left _ _ g.third)

theorem move (h : Kills I T (n+5))
    (e : ∀ r ∈ I^4, T r + T (x * σ r) = 0) (hx : x - 1 ∈ I)
    (ht : quad X Z D ∈ annih I T (n+2)) :
    quad Z (X+3*D) (-X-Z-2*D) ∈ annih I T (n+2) := by
  have hr := g.carry h e hx (q := quad X Z D) (by
    rw [quad,pow_two]
    exact Ideal.mul_mem_mul g.d (I.sub_mem
      (I.add_mem (I.mul_mem_left _ g.x) (I.mul_mem_left _ g.d)) g.z)) ht
  have hl : σ (quad X Z D) - quad Z (X+3*D) (-X-Z-2*D) ∈ I^3 := by
    apply g.mul_congr g.d _ g.third
    · simp only [map_add,map_sub,map_mul,map_ofNat]
      rw [show 2*σ X+3*σ D-σ Z-(2*Z+3*(-X-Z-2*D)-(X+3*D)) =
            2*(σ X-Z)+3*(σ D-(-X-Z-2*D))-(σ Z-(X+3*D)) by ring]
      exact Submodule.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ g.fst)
        (Ideal.mul_mem_left _ _ g.third)) g.snd
    · exact I.sub_mem (I.add_mem (I.mul_mem_left _ g.z) (I.mul_mem_left _ g.next.d)) g.next.z
  have hm := h.power (k := 3) (l := n+2) (by omega) hl
  simpa using (annih I T (n+2)).sub_mem hr hm

end Turn

end
end OctonionRank.RankTwenty.Numerical
