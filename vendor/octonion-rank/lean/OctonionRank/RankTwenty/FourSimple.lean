module

public import OctonionRank.RankTwenty.FourDoubleSix

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


theorem fourteen : 14 ≤ s.card := by
  by_contra! hn
  have hs : s.card = 13 := le_antisymm (by omega) h.thirteen
  obtain ⟨i,j,g,g',he⟩ := h.B_pair hs
  obtain ⟨w,hw,hw',hi,hj⟩ := pair_zero_first h.flag.dim a i j
  let Z := nextKernel x ⊓ prevKernel w
  have hl : Z ≤ nextKernel x := inf_le_left
  have hz : finrank F Z ≤ 3 := (pair_inter_next h.flag.first (h.flag.left hw) hw').le
  obtain ⟨k,u,hu,e,δ,hd,hr,y,hy,hk⟩ := h.C_split hs hl hz (h.C_pair_cut g g' he hw hi hj)
  have hne : u ∉ Submodule.span F {z} := by
    by_cases hm : group a W k = group a W i
    · exact h.noncentral e g' (by rw [hm]; exact he)
    exact h.noncentral e g hm
  have hsz := h.C_center_mem hz (show z ∈ Z from ⟨mem_next.mpr h.flag.product,h.flag.right hw⟩)
    hu e hne hd hr hy hk
  have hv := h.C_center_clear hs hl (h.shared (h.active.ge e.active) e.mem e.ne).2.2.2
    hsz (hr.ge.trans ((match_short_rank hd).trans (projDim_le_dim _ _ _))) hy hk
  exact h.last_impossible hs e hy.1 hk hne (h.last_weight hs hv hy
    (fun h => hk (by rw [h,map_zero])))

end FourCut

namespace Four
variable (h : Four a b c x I)
include h

variable [IsAlgClosed F]


theorem A_simple (hi : i ∈ I) : group a (prevKernel x) i = {i} := by
  obtain ⟨_,g⟩ := h.at_label hi
  have ha := h.A_full.ge hi
  have hg := group_self ha
  have := Finset.card_sdiff_add_card_eq_card ((group_sub _ _ i).trans h.A_full.le)
  have := g.fourteen
  have := h.card
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hg)
    (by rw [Finset.card_singleton]; omega)).symm

theorem C_simple (hi : i ∈ I) : group c (nextKernel x) i = {i} := by
  have he := h.reverse.A_simple hi
  rwa [← h.reverse.Adef,conjugate_cut,h.Cdef,conjugate_group] at he

theorem single_cut (hi : i ∈ I) :
    ∃ z, FourCut a b c x z I (I.erase i) (cutRow a (prevKernel x) i) := by
  have hh := h.at_label hi
  rwa [h.A_simple hi,Finset.sdiff_singleton_eq_erase] at hh

end Four

end
end OctonionRank.RankTwenty
