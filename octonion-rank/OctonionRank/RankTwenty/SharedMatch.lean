module

public import OctonionRank.RankTwenty.Shared

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {d : I → F} {t : Vec 8 F}

theorem ShortPair.all_nonzero (p : ShortPair a b W Y I I) (hb : used b Y = I)
    (hd : d ∈ multiplierSpace a b W Y I) (hn : d ≠ 0) (i : I) : d i ≠ 0 := by
  have hle := match_cover hd (p.dim.le.trans (p.full hd hn).ge)
  exact lanes_mem.mp (hle (Finset.mem_inter.mpr ⟨hb.ge i.property,i.property⟩))

theorem ShortPair.fit_eq (p : ShortPair a b W Y I I) (hb : used b Y = I)
    (hd : d ∈ multiplierSpace a b W Y I) (hn : d ≠ 0) (hw : w ∈ W) (hu : u ∈ Y)
    (hf : Fits a b d w u) : supp a w = supp b u :=
  hf.supp_eq (p.all_nonzero hb hd hn) ((supp_subset hw).trans p.active.le)
    ((supp_subset hu).trans hb.le)

theorem ShortPair.fit_group (p : ShortPair a b W Y I I) (hb : used b Y = I)
    (hd : d ∈ multiplierSpace a b W Y I) (hn : d ≠ 0) (hi : i ∈ I) :
    RankTwenty.group a W i = RankTwenty.group b Y i := by
  have hr := p.dim.le.trans (p.full hd hn).ge
  apply Finset.Subset.antisymm
  · intro j hj
    have hj' := p.active.le (group_sub _ _ _ hj)
    apply group_of_kernel (hb.ge hi) (hb.ge hj')
    intro u hu he
    obtain ⟨w,hw,hf⟩ := fit_onto hd hr hu
    have hf' := p.fit_eq hb hd hn hw hu hf
    have hz : a i w = 0 := notMem_supp.mp (by rw [hf']; exact notMem_supp.mpr he)
    exact notMem_supp.mp (by rw [← hf']; exact notMem_supp.mpr (group_kill hw hz hj))
  · intro j hj
    have hj' := hb.le (group_sub _ _ _ hj)
    apply group_of_kernel (p.active.ge hi) (p.active.ge hj')
    intro w hw he
    obtain ⟨u,hu,hf⟩ := fit_exists hd hw
    have hf' := p.fit_eq hb hd hn hw hu hf
    have hz : b i u = 0 := notMem_supp.mp (by rw [← hf']; exact notMem_supp.mpr he)
    exact notMem_supp.mp (by rw [hf']; exact notMem_supp.mpr (group_kill hu hz hj))

theorem partner_pencil (hx : Point x) (hz : Point z)
    (hz' : z ∈ nextKernel x) (ht : t ∈ nextKernel z) (hn : t ∉ prevKernel x)
    (hv : v ∈ nextKernel x) (he : v ∈ prevKernel t) : v ∈ Submodule.span F {z} := by
  by_contra hh
  have hp := span_pair_pencil (next_singular hx.1) hz' hz.1 hv hh
  exact hn (hp.incident (mem_N_iff.mpr (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr (mem_next.mp ht)))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr he)))
    (mem_P_iff.mpr (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hz')
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv))))

namespace Shared
variable [Infinite F] (h : Shared a b c x z I W Y Z)
include h

theorem zero_cross (g : SixCut b c a z t I I Y W)
    (hd : d ∈ multiplierSpace a b W Y I) (hn : d ≠ 0) :
    matchDim b c Y (prevKernel t) I = 0 := by
  have htx : t ∉ prevKernel x := by
    intro ht
    apply h.outside
    rw [g.flag.space]
    exact ⟨mem_prev.mpr h.flag.product,mem_next.mpr (mem_prev.mp ht)⟩
  apply Submodule.finrank_eq_zero.mpr
  apply bot_unique
  intro e he
  change e = 0
  funext i
  obtain ⟨u,hu,hbu⟩ := mem_used.mp (h.second_full.ge i.property)
  obtain ⟨v,hv,hg⟩ := fit_exists he hu
  obtain ⟨w,hw,hf⟩ := fit_onto hd (h.pair.dim.le.trans (h.pair.full hd hn).ge) hu
  have hh := h.flag.match_C h.first.law h.first.two h.cy.active (match_comp hd he) hw (hf.comp hg)
  have hz := partner_pencil h.flag.first h.flag.last (mem_next.mpr h.flag.product)
    (mem_next.mpr g.flag.product) htx hh hv
  have hz' := (Submodule.span_singleton_le_iff_mem _ _).mpr h.second.silent hz
  exact (mul_eq_zero.mp ((hg i).symm.trans (mem_evaluate_ker.mp hz' _ i.property))).resolve_right hbu

theorem four_pivots (hd : d ∈ multiplierSpace a b W Y I) (hn : d ≠ 0) :
    Nonempty (PivotsOn b a Y (nextKernel z) I 4) := by
  obtain ⟨t,g⟩ := h.cz
  have hh := g.lower
  rw [h.zero_cross g hd hn,h.first.card,h.rankA] at hh
  have hl : 4 ≤ matchDim b a Y (nextKernel z) I := by omega
  rw [← h.second_full] at hl ⊢
  exact pick_on hl

end Shared

end
end OctonionRank.RankTwenty
