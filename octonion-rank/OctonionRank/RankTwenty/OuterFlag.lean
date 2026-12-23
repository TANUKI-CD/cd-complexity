module

public import OctonionRank.RankTwenty.OuterBasis

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ρ X : Type*} {a b : ρ → E} {r : ρ → ℤ} {d : ρ → Γ}
  {S : Submodule F E} {u v : E} {B : Cone F Γ X σ}

def squareDegree (d : ρ → Γ) (k : ρ × ρ) := d k.1 + d k.2

theorem outer_lower {u v : E} {s t : Set ρ} {k : ρ × ρ}
    (hu : u ∈ part F a s) (hv : v ∈ part F a t)
    (hl : ∀ i ∈ s, ∀ j ∈ t, r i + r j < squareDegree r k) :
    outer F u v ∈ part F (outerFrame F a) (before (squareDegree r) k) := by
  apply bilinear_part hu hv
  intro i hi j hj
  exact part_mem F (outerFrame F a) (i := (i,j)) (hl i hi j hj)

theorem Triangular.outer (h : Triangular F r a b) :
    Triangular F (squareDegree r) (outerFrame F a) (outerFrame F b) := by
  intro k
  let i := k.1
  let j := k.2
  have hi : b i ∈ part F a {l | r l ≤ r i} :=
    h.mem (fun _ _ h h' => (h'.trans_le h).le) (le_refl (r i))
  have ha := outer_lower (r := r) (k := k) hi (h j) (fun _ h _ h' => add_lt_add_of_le_of_lt h h')
  have hb := outer_lower (r := r) (k := k) (h i) (part_mem F a (Set.mem_singleton j))
    (by rintro _ h l rfl; exact add_lt_add_left h _)
  rw [map_sub] at ha
  rw [map_sub,LinearMap.sub_apply] at hb
  have ht := Submodule.add_mem _ ha hb
  rw [sub_add_sub_cancel] at ht
  exact ht

theorem Filtered.outer {X : Type*} {B : Cone F Γ X σ} {a : X → ρ → E}
    {d : ρ → Γ} [Fintype ρ] [FiniteDimensional F E] (h : Filtered B r d a) :
    Filtered B (squareDegree r) (squareDegree d) (fun x => outerFrame F (a x)) := by
  refine ⟨fun x => outer_independent (h.independent x),fun x => ?_⟩
  obtain ⟨b,hb,he⟩ := h.adapt x
  exact ⟨fun y => outerFrame F (b y),fun k => (hb k.1).bilinear (hb k.2) _,
    he.mono fun _ h => h.outer⟩

theorem HasLines.outer [Fintype ρ] [FiniteDimensional F E] {U : X → Submodule F E}
    (h : HasLines B U d) : HasLines B (outerSpace ∘ U) (squareDegree d) := by
  obtain ⟨r,a,ha,rfl⟩ := h
  exact ⟨_,_,ha.outer,funext fun _ => outer_span rfl⟩

theorem outer_sum [Fintype ρ] (d : ρ → Γ) :
    (∑ k, t (squareDegree d k)) = (∑ j, t (d j))^2 := by
  rw [Fintype.sum_prod_type,pow_two,Finset.sum_mul_sum]
  simp only [squareDegree,t_add]

end
end OctonionRank.RankTwenty.Hilbert
