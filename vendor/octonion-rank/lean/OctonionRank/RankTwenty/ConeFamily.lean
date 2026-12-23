module

public import OctonionRank.RankTwenty.ConeEntire

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {φ : Y → X} {v : Y → E} {o : Y}
  {U : X → Submodule F E} {r : ℕ}

variable {g : Degrees ι} {u : X → E} {x : X} {S : Set X}

theorem RegV.nonzero [FiniteDimensional F E] (hu : RegV B x g u) (hn : u x ≠ 0) :
    ∀ᶠ t in B.near x, u t ≠ 0 := by
  obtain ⟨j,hj⟩ := Cone.coord_ne (finBasis F E) hn
  filter_upwards [(hu _).nonzero hj] with t ht he
  exact ht (by rw [he,map_zero])

theorem Cone.closed_iff : B.Closed S ↔ ∀ x ∉ S, ∀ᶠ y in B.near x, y ∉ S := by
  constructor
  · intro h x hx
    obtain ⟨g,f,hf,hn,he⟩ := h x hx
    exact ⟨_,_,hf,hn,fun y hy hm => hy (he y hm)⟩
  intro h x hx
  obtain ⟨g,f,hf,hn,he⟩ := h x hx
  exact ⟨_,_,hf,hn,fun y hy => by_contra (fun h' => he y h' hy)⟩

theorem Cone.closed_zero [FiniteDimensional F E] (hu : ∀ x, RegV B x g u) :
    B.Closed {x | u x = 0} := closed_iff.mpr fun x hx => (hu x).nonzero hx

theorem Family.closed_mem [FiniteDimensional F E] (h : Family B U r) (hu : ∀ x, RegV B x g u) :
    B.Closed {x | u x ∈ U x} := by
  apply Cone.closed_iff.mpr
  intro x hx
  obtain ⟨e,he,l,hl,hh⟩ := h.coordinates x
  let m := fun y => ∑ i, l y (u y) i • e y i
  have hm : RegV B x g m := by
    apply RegV.sum_fn
    intro i _
    have ht := RegV.smul (hl (hu x) i) (he i)
    rw [sub_zero,add_zero] at ht
    exact ht
  have hn : (u-m) x ≠ 0 := by
    intro ht
    apply hx
    have hs := (Cone.at_point hh).2
    change u x ∈ U x
    rw [sub_eq_zero.mp (show u x - m x = 0 from ht),← hs]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self _)))
  filter_upwards [((hu x).sub hm).nonzero hn,hh] with y hy he' hu'
  change u y ∈ U y at hu'
  rw [← he'.2] at hu'
  exact hy (sub_eq_zero.mpr (he'.1.reconstruct hu').symm)

namespace Cone
def aboveSet (U : X → Submodule F E) : Set (X × Punctured E) :=
  {y | (y.2 : E) ∈ U y.1}

abbrev Above (U : X → Submodule F E) := ↥(aboveSet U)

def base {U : X → Submodule F E} (y : Above U) := y.1.1
def vec {U : X → Submodule F E} (y : Above U) : E := y.1.2

theorem vec_ne (y : Above U) : vec y ≠ 0 := y.1.2.property
theorem vec_mem (y : Above U) : vec y ∈ U (base y) := y.property

def over (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (U : X → Submodule F E) :=
  B.extend a (base (U := U)) vec

theorem over_base (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (U : X → Submodule F E) :
    Projection B (B.over a U) base Sum.inl (baseDeg ι) := B.extend_base _ _ _

theorem over_vec (B : Cone F (Degrees ι) X σ) [Finite α] (a : Basis α F E)
    (U : X → Submodule F E) (y : Above U) :
    RegV (B.over a U) y (fiberDeg ι) vec := B.extend_vector a _ _ _

theorem over_complete [FiniteDimensional F E] [Finite α] [DecidableEq ι]
    (hb : B.Complete) (a : Basis α F E) (h : Family B U r) : (B.over a U).Complete := by
  have hp := B.extend_base a Prod.fst (fun y : X × Punctured E => (y.2 : E))
  have hc : (B.entire a).Closed (aboveSet U) := (hp.family h).closed_mem
    (B.extend_vector a Prod.fst (fun y : X × Punctured E => (y.2 : E)))
  have he : B.over a U = (B.entire a).sectionAtSet (aboveSet U) := by
    unfold over entire sectionAtSet along extend
    congr 1
    funext j
    cases j <;> rfl
  rw [he]
  exact hc.complete (entire_complete hb a)

end Cone

end
end OctonionRank.RankTwenty.Hilbert
