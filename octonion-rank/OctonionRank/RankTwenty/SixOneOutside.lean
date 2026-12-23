module

public import OctonionRank.RankTwenty.SixSingularPick

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem NullFlag.dual_flag (g : NullFlag W x z) :
    NullFlag (conjugateSpace W) (conjEquiv z) (conjEquiv x) := by
  refine ⟨g.last.conj,g.first.conj,?_,?_,?_⟩
  · intro u hu
    have hh := conj_mem_prev.mpr (g.right (mem_conjugateSpace.mp hu))
    rwa [conj_twice] at hh
  · intro u hu
    have hh := conj_mem_next.mpr (g.left (mem_conjugateSpace.mp hu))
    rwa [conj_twice] at hh
  have he : conjugateSpace W = W.map conjEquiv.toLinearMap := by
    ext u
    constructor
    · exact fun hu => ⟨_,mem_conjugateSpace.mp hu,conj_twice _⟩
    rintro ⟨t,ht,rfl⟩
    exact conjugate_mem.mpr ht
  rw [he,dim_map _ conjEquiv.injective,g.dim]

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


omit [Infinite F] in
theorem plane_live (m : PlaneB a b W z d w₀) {i : Labels} (hi : a i w₀ ≠ 0)
    (hw : w ∈ W) (hn : w ≠ 0) (hh : a i w = 0) (hg : Fits a b d w u) :
    u ∉ Submodule.span F {x} := by
  intro h₀
  have hk := hg.ker.mp ((Submodule.span_singleton_le_iff_mem _ _).mpr h.silent h₀)
  have hw' := (m.line h.flag.dim).le ⟨hw,hk⟩
  exact hi (span_nonzero_mem (Submodule.mem_span_singleton.mp hw').choose_spec.symm hn
    (show w ∈ (a i).ker from hh))

variable (f : NullFlag Z y x)
include f


theorem central_cross (hd : d ∈ multiplierSpace a b W (prevKernel z) s)
    (hb : Fits a b d w u) (hf : Fits a c e w v') (hc : v' ∈ Submodule.span F {z})
    (hv : v ∈ Z) (hg : Fits a c e y v) : zorn u v = 0 := by
  obtain ⟨b₀,hb₀,hf₀⟩ := fit_exists hd (h.y_mem f)
  have hv' := (Submodule.span_singleton_le_iff_mem _ _).mpr h.singular_pairing hc
  have he := h.cross_swap hv hv' hf₀ hb hg hf
  have hz : v' ∈ nextKernel b₀ :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (show z ∈ nextKernel b₀ from hb₀) hc
  exact (partner_eq_zero _ _).mp (he.trans ((partner_eq_zero _ _).mpr hz))

theorem plane_outside (ht : 2 ≤ matchDim a c W (nextKernel x) s)
    (g : SupportedB a b W z s i) (m : PlaneB a b W z d w₀) (hi : a i w₀ ≠ 0) :
    a i y ≠ 0 := by
  intro h₀
  obtain ⟨e,he,hn,v,hv,hg⟩ := h.C_pick ht (h.y_mem f)
  obtain ⟨w,hw,hnw,v',_,hf,hc⟩ := h.plane_C_center m g hi he
  have hw' := h.inside_zero f g h₀ he hn hv hg hw
    (h.central_fit hw hc hf (h.y_mem f) hg)
  obtain ⟨u,hu,hb⟩ := fit_exists m.mem hw
  have hu' := h.plane_live m hi hw hnw hw' hb
  have hh := h.central_cross f m.mem hb hf hc hv hg
  have hv' : v ≠ 0 := fun h' => h.axis_noncentral f he hn hg (h'.symm ▸ Submodule.zero_mem _)
  have hk := Pencil.product hv' (h.right hv) h.flag.first.1 (mem_prev.mpr hh) hu'
    (h.flag.left m.kill.1) (mem_P.mp (m.kernel h.six.law h.active) _ (hb.short hu))
  exact hi (h.inside_zero f g h₀ he hn hv hg m.kill.1 hk)

theorem one_outside : ∃ i, SupportedB a b W z s i ∧ a i y ≠ 0 := by
  rcases h.match_options with ⟨hb,_⟩|⟨_,hc⟩
  · obtain ⟨l,r,e⟩ := h.B_three hb.ge
    by_contra! he
    exact f.first.1 (e.basis.total _ (h.y_mem f) fun k => he _ (e.supported k))
  rcases h.B_shape with ⟨i,j,g,g',hd⟩|⟨i,g,d,hd,hr,w₀,hw,hn⟩
  · rcases h.pair_outside f hc.ge g g' hd with hi|hj
    · exact ⟨i,g,hi⟩
    exact ⟨j,g',hj⟩
  exact ⟨i,g,h.plane_outside f hc.ge g (show PlaneB a b W z d w₀ from
    ⟨hd,hr,hw,fun hh => hn (by rw [hh,map_zero])⟩) hn⟩

omit f in
theorem opposite_outside : ∃ y i, NullFlag Z y x ∧ OtherB c b Z x y s i ∧ c i z ≠ 0 := by
  obtain ⟨y,g,h',_⟩ := h.opposite
  obtain ⟨i,d,hi⟩ := h'.one_outside h.flag.dual_flag
  rw [pull_apply,conj_twice] at hi
  exact ⟨y,i,g,BackCut.transfer h' d,hi⟩


end SixCut

end
end OctonionRank.RankTwenty
