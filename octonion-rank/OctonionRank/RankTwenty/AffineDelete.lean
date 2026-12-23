module

public import OctonionRank.RankTwenty.AffineCoordinate

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Hilbert.System Filter
variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ} {a : Basis α F E} {x : X}
  {g : Degrees (More ι)} {d : Degrees ι} {S : Set X}
  {U W : X → Submodule F E} {f l : X → Module.Dual F E} {v : X → E}
  {u : X × E → F}

theorem CutLine.mem_iff (h : CutLine B U W d f) (y : X) (v : E) :
    v ∈ W y ↔ v ∈ U y ∧ f y v = 0 := by
  rw [← h.ker]
  rfl

theorem CutLine.coordinate [Finite α] [FiniteDimensional F E] [Infinite F]
    (h : CutLine B U W d f) (hu : Bundled B U) (a : Basis α F E) (S : Set X) (x : X) :
    Coordinate (B.wide a) (x,0) (region S U) (region S W) (enlarge ι (d,1)) (linAt f) := by
  obtain ⟨l,hl,hl'⟩ := (h.reg.atPoint x).extend hu
  obtain ⟨v,hv,hv'⟩ := h.local_rep hu.gen x
  have he : SameOn (B.wide a) (x,0) (region S U) (linAt l) (linAt f) := by
    rw [SameOn,Cone.near_zero_iff]
    exact hl'.mono fun y hy w hw => hy w hw.2
  refine ⟨fun p hp => ⟨hp.1,h.le _ hp.2⟩,fun p hp => ((h.mem_iff _ _).mp hp.2).2,
    ⟨_,reg_linAt a hl,he⟩,fun _ _ => h.cancel,?_⟩
  intro g u hr hz
  have ht := variation_linAt a hl hv.1
  obtain ⟨q,hq,he'⟩ := ht.difference hr
  have hd : ∀ᶠ p in (B.wide a).near (x,0), p ∈ region S U → removeAt l v p ∈ region S W := by
    rw [Cone.near_zero_iff]
    filter_upwards [hl',hv.2,hv'] with y hy hv hd w hw
    refine ⟨hw.1,(h.mem_iff _ _).mpr ?_⟩
    change projectOff (l y) (v y) w ∈ U y ∧ f y (projectOff (l y) (v y) w) = 0
    rw [projectOff_apply,hy _ hw.2]
    exact ⟨Submodule.sub_mem _ hw.2 (Submodule.smul_mem _ _ hv),
      by rw [map_sub,map_smul,hd,smul_eq_mul,mul_one,sub_self]⟩
  have hz' := ht.regular.tendsto.eventually (p := fun t => t ∈ region S W → u t = 0)
    (by rw [ht.fix]; exact hz)
  refine ⟨q,hq,?_⟩
  filter_upwards [he,he',hd,hz'] with y h₁ h₂ h₃ h₄ hy
  rw [h₄ (h₃ hy),sub_zero,h₁ hy] at h₂
  exact h₂.symm

end
end OctonionRank.RankTwenty.Hilbert
