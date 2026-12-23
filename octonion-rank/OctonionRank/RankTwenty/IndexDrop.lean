module

public import OctonionRank.RankTwenty.IndexOrbit

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


theorem annih_up (g : I ≤ Ideal.span {X,Z,D})
    (h₀ : x*X ∈ annih I T n) (h₁ : x*Z ∈ annih I T n) (h₂ : x*D ∈ annih I T n) :
    x ∈ annih I T (n+1) := by
  let J : Ideal R := {
    carrier := {r | x*r ∈ annih I T n}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      change x*(a+b) ∈ annih I T n
      rw [mul_add]
      exact Ideal.add_mem _ ha hb
    smul_mem' := fun c a ha => by
      change x*(c • a) ∈ annih I T n
      rw [smul_eq_mul,mul_left_comm]
      exact Ideal.mul_mem_left _ _ ha }
  have hj : I ≤ J := g.trans (Ideal.span_le.mpr <| by
    intro r hr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl
    · exact h₀
    · exact h₁
    · exact h₂)
  apply mem_annih.mpr
  intro r hr
  rw [pow_succ'] at hr
  refine Submodule.mul_induction_on (C := fun a => T (x*a) = 0) hr ?_ ?_
  · intro a ha b hb
    rw [← mul_assoc]
    exact mem_annih.mp (hj ha) b hb
  · intro a b ha hb
    rw [mul_add,map_add,ha,hb,add_zero]

theorem cubic_cancel (a : (X^2-Z^2)*D = 0)
    (b : (2*D*X+3*D^2)*X = 0) (c : (2*D*X+3*D^2)*D = 0)
    (e : (D*Z)*Z = 0) :
    D^3 = 0 ∧ D^2*X = 0 := by
  have h : D^2*X = 0 := by
    apply cancel_nat 3 (by decide)
    norm_num
    linear_combination b - 2*a - 2*e
  refine ⟨?_,h⟩
  apply cancel_nat 3 (by decide)
  norm_num
  linear_combination c - 2*h

theorem Quadratics.dsq (h : Quadratics (annih I T (n+2)) X Z D)
    (hi : I ≤ Ideal.span {X,Z,D}) (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) :
    D^2 ∈ annih I T (n+2) := by
  let J := annih I T (n+1)
  let f := Ideal.Quotient.mk J
  have eqs : ∀ a : R, a ∈ J ↔ f a = 0 := fun _ => Ideal.Quotient.eq_zero_iff_mem.symm
  have a := (eqs _).mp (annih_drop_one h.sq hd)
  have b := (eqs _).mp (annih_drop_one h.first hx)
  have c := (eqs _).mp (annih_drop_one h.first hd)
  have e := (eqs _).mp (annih_drop_one h.second hz)
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat] at a b c e
  obtain ⟨h₀,h₁⟩ := cubic_cancel (X := f X) (Z := f Z) (D := f D) a b c e
  apply annih_up hi
  · rw [eqs,map_mul,map_pow]
    exact h₁
  · rw [pow_two,mul_assoc]
    rw [mul_comm D]
    exact annih_drop_one h.second hd
  · rw [← pow_succ,eqs,map_pow]
    exact h₀

theorem Quadratics.lines (h : Quadratics (annih I T (n+2)) X Z D)
    (hi : I ≤ Ideal.span {X,Z,D}) (hx : X ∈ I) (hz : Z ∈ I) (hd : D ∈ I) :
    D ∈ annih I T (n+3) ∧ X+Z ∈ annih I T (n+3) := by
  let J := annih I T (n+2)
  have hs := h.dsq hi hx hz hd
  have ht : 3*D^2 ∈ J := J.mul_mem_left _ hs
  have ha : (X+Z)*Z ∈ J := by
    apply cancel_ideal 2 (by decide)
    norm_num
    rw [show 2*((X+Z)*Z) = 2*X*Z+2*Z^2-3*D^2 + 3*D^2 by ring]
    exact J.add_mem h.cross ht
  have hb : D*X ∈ J := by
    apply cancel_ideal 2 (by decide)
    norm_num
    rw [show 2*(D*X) = 2*D*X+3*D^2-3*D^2 by ring]
    exact J.sub_mem h.first ht
  refine ⟨annih_up hi hb h.second (by rwa [← pow_two]),annih_up hi ?_ ha ?_⟩
  · rw [show (X+Z)*X = (X^2-Z^2)+(X+Z)*Z by ring]
    exact J.add_mem h.sq ha
  · rw [mul_comm,mul_add]
    exact J.add_mem hb h.second

end
end OctonionRank.RankTwenty.Numerical
