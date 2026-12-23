module

public import OctonionRank.RankTwenty.FourNoPlane

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}
namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


omit [IsAlgClosed F] in
theorem C_outside (g : SingleC a c W x s i u) (hu : u ∉ Submodule.span F {z})
    (hy : y ∈ W) (hi : a i y ≠ 0) : y ∉ nextKernel u := by
  intro hh
  have hm : y ∈ W ⊓ nextKernel u := ⟨hy,hh⟩
  rw [h.flag.C_supported_plane h.whole.law h.active (h.active.ge g.active) g.mem hu] at hm
  exact hi hm.2

omit [IsAlgClosed F] in
theorem C_center_mem (hz : finrank F Z ≤ 3) (hz' : z ∈ Z)
    (hu : u ∈ Z) (g : SingleC a c W x s i u) (hn : u ∉ Submodule.span F {z})
    (hd : δ ∈ multiplierSpace a c W Z s) (hr : projDim a W (lanes s δ) = 2)
    (hy : y ∈ W ⊓ (evaluate a (lanes s δ)).ker) (hi : a i y ≠ 0) :
    z ∈ shortened c Z s (lanes s δ) := by
  obtain ⟨v,hv,p,hp,hvp⟩ := Submodule.mem_sup.mp ((C_join hz hu g hd hr hy hi).2.ge hz')
  have hl : v ∈ prevKernel y := ker_of_supportC h.whole.law h.active.le hy hv.2
  have hm : p ∈ prevKernel y := by
    have hf : v + p ∈ prevKernel y := hvp.symm ▸ (show z ∈ prevKernel y from h.flag.right hy.1)
    simpa using (prevKernel y).sub_mem hf hl
  have he := SixCut.regular_zero (show u ∉ prevKernel y from
    fun he => h.C_outside g hn hy.1 hi (mem_next.mpr (mem_prev.mp he))) hm hp
  rwa [← hvp,he,add_zero]

omit [IsAlgClosed F] in
theorem B_opposite (g : SupportedB a b W z s i) (hv : v ∈ nextKernel x)
    (hn : v ∉ Submodule.span F {z}) (hy : y ∈ W) (hi : a i y ≠ 0)
    (hyv : y ∈ nextKernel v) (hu : u ∈ liftB a b W z s i)
    (hu' : u ∉ Submodule.span F {x}) : partner u v ≠ 0 := by
  intro he
  have hm := h.flag.off_line hu.1 hu' hv he
  rw [h.flag.B_supported_plane h.whole.law h.active g.active hu hu'] at hm
  exact hn (center_of_plane h.flag hm hy hi hyv)

omit [IsAlgClosed F] in
theorem C_center_clear (hs : s.card = 13) (hl : Z ≤ nextKernel x)
    (g : SupportedB a b W z s i)
    (hz : z ∈ shortened c Z s G) (hd : 2 ≤ finrank F (shortened c Z s G))
    (hy : y ∈ W ⊓ (evaluate a G).ker) (hi : a i y ≠ 0) :
    supp c z ⊆ G ∩ s := by
  obtain ⟨v,hv,hn⟩ := away_line hd h.flag.last.1
  obtain ⟨u,hu,hu'⟩ := away_line g.pencil.dim.ge h.flag.first.1
  have hg := group_off hy.1 hy.2 hi
  have hv' := hl hv.1
  have he := h.B_opposite g hv' hn hy.1 hi
    (ker_of_supportC h.whole.law h.active.le hy hv.2) hu hu'
  have hk := short_kernel (c := c) (P := Z) ((group_sub _ _ i).trans h.active.le) hg
  have hno := overlap_off hu (h.four.C_supp hv') (hk hv)
  have ht := h.flag.left (h.flag.partner_in hu.1 hv')
  have hh := h.whole.overlap_two (Finset.inter_subset_right.trans (h.four.C_supp hv')) ht he
  have hc : (I \ s).card = 2 := by have := h.holes; omega
  have heq : overlap b c u v = I \ s := Finset.eq_of_subset_of_card_le hno (by omega)
  have hr : localRank a (I \ s) = (I \ s).card := by
    have := dim_pos_mem (h.whole.law.product_mem hno ht) he
    have := h.whole.omitted_rank (show I \ s ⊆ I from Finset.sdiff_subset)
      (Finset.card_pos.mp (by omega))
    have := localRank_le a (I \ s)
    omega
  have hm := h.four.C_supp (hl hz.1)
  have hd' := h.whole.law.no_overlap (overlap_off hu hm (hk hz))
    ((partner_eq_zero _ _).mpr (mem_next.mpr (mem_prev.mp hu.1))) hr
  intro j hj
  have hj' : j ∈ s := by
    by_contra hh'
    have hb := (mem_overlap.mp (heq.ge (Finset.mem_sdiff.mpr ⟨hm hj,hh'⟩))).1
    exact Finset.notMem_empty j (hd'.le (mem_overlap.mpr ⟨hb,mem_supp.mp hj⟩))
  exact Finset.mem_inter.mpr ⟨short_local hz (Finset.mem_inter.mpr ⟨hj,hj'⟩),hj'⟩

end FourCut

end
end OctonionRank.RankTwenty
