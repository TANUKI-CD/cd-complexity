module

public import OctonionRank.RankTwenty.SixInside

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem NullFlag.dual_incident (g : NullFlag W x z) (hv : v ∈ nextKernel x)
    (hn : v ∉ Submodule.span F {z}) (hw : w ∈ W) (hu : u ∈ prevKernel z)
    (hwv : zorn v w = 0) (huv : zorn u v = 0) : zorn w u = 0 := by
  have hp := span_pair_pencil (next_singular g.first.1) (mem_next.mpr g.product)
    g.last.1 hv hn
  apply hp.incident
  · rw [mem_N_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,
      Submodule.span_singleton_le_iff_mem]
    exact ⟨g.right hw,hwv⟩
  rw [mem_P_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,
    Submodule.span_singleton_le_iff_mem]
  exact ⟨hu,huv⟩

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (f : NullFlag Z y x)
include f


variable (h₂ : 2 ≤ matchDim a c W (nextKernel x) s) (hi : InsideAt a c W Z x y s)
include h₂ hi

theorem inside_outside (g : SupportedB a b W z s i) : a i y ≠ 0 := by
  obtain ⟨w,hw,hnw⟩ := mem_used.mp g.active
  obtain ⟨d,hd,hn,u,hu,hf⟩ := h.C_pick h₂ hw
  obtain ⟨v,hv,hg⟩ := fit_exists hd (h.y_mem f)
  intro h₀
  exact hnw (h.inside_zero f g h₀ hd hn (hi d hd v hv hg) hg hw
    ((h.full_symm hw (h.y_mem f) hf hg).trans (mem_prev.mp (f.left hu))))

theorem inside_product (g : SupportedB a b W z s i)
    (hd : d ∈ multiplierSpace a b W (prevKernel z) s)
    (hw : w ∈ W) (hh : a i w = 0) (hu : u ∈ prevKernel z) (hb : Fits a b d w u) :
    zorn w u = 0 := by
  obtain ⟨e,he,hn,v',hv',hf⟩ := h.C_pick h₂ hw
  obtain ⟨v,hv,hg⟩ := fit_exists he (h.y_mem f)
  have hc := h.outside_value f g (h.inside_outside f h₂ hi g) hv' hw hh hf
  have hm := h.central_cross f hd hb hf hc (hi e he v hv hg) hg
  exact h.flag.dual_incident hv (h.axis_noncentral f he hn hg) hw hu
    (h.central_fit hw hc hf (h.y_mem f) hg) hm

theorem inside_no_plane (g : SupportedB a b W z s i)
    (m : PlaneB a b W z d w₀) (hne : a i w₀ ≠ 0) : False := by
  have hp := pencil_at_group h.flag.sing h.flag.dim g.active
  rw [group_ker_eq g.active] at hp
  obtain ⟨w,hw,hn⟩ := exists_nonzero_of_dim (W := W ⊓ (a i).ker) (by rw [hp.dim]; decide)
  have h₀ : a i w = 0 := hw.2
  obtain ⟨u,hu,hb⟩ := fit_exists m.mem hw.1
  apply h.plane_live m hne hw.1 hn h₀ hb
  rw [← h.flag.lineB,mem_N_iff]
  have hl : W ⊓ (a i).ker ≤ prevKernel u := by
    intro t ht
    obtain ⟨u',hu',hb'⟩ := fit_exists m.mem ht.1
    have h₁ : a i t = 0 := ht.2
    have he := hb.symm_product hb' h.six.law ((supp_subset hw.1).trans h.active.le)
      ((supp_subset ht.1).trans h.active.le)
    exact (product_polarize h.six.two (h.inside_product f h₂ hi g m.mem hw.1 h₀ hu hb)
      (h.inside_product f h₂ hi g m.mem ht.1 h₁ hu' hb')
      (h.inside_product f h₂ hi g m.mem (W.add_mem hw.1 ht.1)
        (by rw [map_add,h₀,h₁,zero_add]) ((prevKernel z).add_mem hu hu') (hb.add hb')) he).2
  have hh := add_line_eq (show W ⊓ (a i).ker ≤ W from inf_le_left)
    (cut_dim W m.kill.1 hne) m.kill.1 (fun he => hne he.2)
  exact hh.ge.trans (sup_le hl ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (mem_prev.mpr (mem_P.mp (m.kernel h.six.law h.active) _ (hb.short hu)))))

theorem inside_pair :
    ∃ i j, SupportedB a b W z s i ∧ SupportedB a b W z s j ∧
      Disjoint (group a W i) (group a W j) ∧ a i y ≠ 0 ∧ a j y ≠ 0 := by
  rcases h.B_shape with ⟨_,_,g,g',hd⟩|⟨i,g,d,hd,hr,w,hw,hn⟩
  · exact ⟨_,_,g,g',hd,h.inside_outside f h₂ hi g,h.inside_outside f h₂ hi g'⟩
  exact (h.inside_no_plane f h₂ hi g (show PlaneB a b W z d w from
    ⟨hd,hr,hw,fun he => hn (by rw [he,map_zero])⟩) hn).elim


end SixCut

end
end OctonionRank.RankTwenty
