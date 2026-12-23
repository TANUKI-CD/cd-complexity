module

public import OctonionRank.RankTwenty.LeadingSqueeze

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Leading
variable {T S R : Index (Degrees ι)} {g a b : Degrees ι} {n k : ℕ} {s : ℚ}

variable {w : List (Degrees ι × ℕ)}

variable {U : Index (Degrees (More ι))} {m : ℤ}

def level (U : Index (Degrees (More ι))) (m : ℤ) :=
  subst (baseDeg ι) (twist (t (-(m • fiberDeg ι))) U)

theorem level_value (U : Index (Degrees (More ι))) (m : ℤ) (g : Degrees ι) :
    value (level U m) g = value U (enlarge ι (g,m)) := by
  rw [level,value_subst,value_shift,sub_neg_eq_add,grow_deg]

theorem level_poly (hu : Poly U) (m : ℤ) : Poly (level U m) := (hu.twist _).subst _

theorem level_twist (U : Index (Degrees (More ι))) (m : ℤ) (p : Twists (Degrees ι)) :
    level (twist (send (baseDeg ι) p) U) m = twist p (level U m) := by
  apply LinearMap.ext
  intro r
  simp only [level,subst_apply,twist_apply,map_mul]
  congr 1
  ring

theorem level_difference (U : Index (Degrees (More ι))) (m : ℤ) (a : Degrees ι) (n : ℕ) :
    level (twist (gap (baseDeg ι a)^n) U) m = twist (gap a^n) (level U m) := by
  rw [← level_twist,map_pow,send_gap]

theorem level_eventually {P : Degrees (More ι) → Prop}
    (h : ∀ᶠ m : ℤ in atTop, ∀ g, P (enlarge ι (g,m))) :
    ∀ᶠ a in atTop, P a := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨enlarge ι (0,m),fun a ha => ?_⟩
  have he := hm (a (.inr ())) (ha (.inr ())) (fun i => a (.inl i))
  exact (enlarge ι).apply_symm_apply a ▸ (show P (enlarge ι ((enlarge ι).symm a)) from he)

theorem eventual_level {P : Degrees (More ι) → Prop}
    (h : ∀ᶠ a in atTop, P a) :
    ∀ᶠ m : ℤ in atTop, ∀ᶠ g in atTop, P (enlarge ι (g,m)) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨b (.inr ()),fun m hm =>
    eventually_atTop.mpr ⟨fun i => b (.inl i),fun g hg => hb _ ?_⟩⟩
  rintro (i|_)
  · exact hg i
  exact hm

theorem level_zero [Finite ι] (hu : Poly U) (h : ∀ᶠ m : ℤ in atTop, level U m = 0) : U = 0 := by
  apply poly_zero hu
  apply level_eventually
  filter_upwards [h] with m hm g
  rw [← level_value,hm]
  rfl

def lift (w : List (Degrees ι × ℕ)) := w.map fun p => (baseDeg ι p.1,p.2)

theorem lift_product (w : List (Degrees ι × ℕ)) :
    product (lift w) = send (baseDeg ι) (product w) := by
  induction w with
  | nil => simp [product,lift]
  | cons p w ih =>
    obtain ⟨a,k⟩ := p
    change product ((baseDeg ι a,k)::lift w) = _
    rw [product_cons,product_cons,ih,map_mul,map_pow,send_gap]

theorem lift_positive (hw : Positive w) : Positive (lift w) := by
  rintro _ hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  rintro (i|_)
  · exact hw p hp i
  exact le_rfl

theorem lift_shape [Finite ι] (hu : Poly U)
    (h : ∀ᶠ m in atTop, Shape (level U m) w) : Shape U (lift w) := by
  induction w generalizing U with
  | nil => trivial
  | cons p w ih =>
    obtain ⟨a,k⟩ := p
    change Shape U ((baseDeg ι a,k)::lift w)
    rw [Shape]
    constructor
    · apply level_zero (hu.twist _)
      filter_upwards [h] with m hm
      rw [level_difference]
      exact hm.1
    apply ih (hu.twist _)
    filter_upwards [h] with m hm
    rw [level_difference]
    exact hm.2

end Leading

end
end OctonionRank.RankTwenty.Hilbert
