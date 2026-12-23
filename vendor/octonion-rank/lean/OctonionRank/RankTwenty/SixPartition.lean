module

public import OctonionRank.RankTwenty.SixNoShare

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem small_equal (h : Lower a 6) (hp : Point x)
    (hs : supp a x ⊆ G) (hg : G.card ≤ 6) : supp a x = G :=
  Finset.eq_of_subset_of_card_le hs (hg.trans (h x hp))

theorem sum_of_shorts (hp : finrank F P = 4) (hs : (evaluate c s).ker = ⊥)
    (hd : Disjoint G H) (hu : 2 ≤ finrank F (shortened c P s G))
    (hv : 2 ≤ finrank F (shortened c P s H)) :
    P = shortened c P s G ⊔ shortened c P s H := by
  have hh : shortened c P s G ⊓ shortened c P s H = ⊥ := by
    apply bot_unique
    intro v hm
    apply hs.le
    apply mem_evaluate_ker.mpr
    intro i hi
    by_cases hn : i ∈ G
    · exact (mem_short.mp hm.2).2 _ hi (Finset.disjoint_left.mp hd hn)
    exact (mem_short.mp hm.1).2 _ hi hn
  symm
  apply Submodule.eq_of_le_of_finrank_le (sup_le (short_le _ _ _ _) (short_le _ _ _ _))
  have he := Submodule.finrank_sup_add_finrank_inf_eq (shortened c P s G) (shortened c P s H)
  rw [hh,finrank_bot] at he
  omega

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem thirteen : s.card = 13 := by rw [h.full,h.six.card]

theorem Z_full : used c Z = s := by rw [h.full,← h.Zdef,h.six.full_both.2]

theorem A_line (hG : G ⊆ s) (hg : projDim a W G ≤ 2) : G.card ≤ 7 := by
  have hh := h.pair.lowA.line h.flag.sing h.flag.dim (hG.trans h.active.ge) hg
  rw [h.active,h.thirteen] at hh
  omega

theorem joint_line (hG : G ⊆ s) (ha : projDim a W G ≤ 2) (hc : projDim c Z G ≤ 2) :
    G.card ≤ 6 := by
  have := projDim_add a W G
  have := projDim_add c Z G
  have := h.pair.dimW
  have := h.pair.dimZ
  obtain ⟨w,hw,hnw⟩ := exists_nonzero_of_dim (W := W ⊓ (evaluate a G).ker) (by omega)
  obtain ⟨v,hv,hnv⟩ := exists_nonzero_of_dim (W := Z ⊓ (evaluate c G).ker) (by omega)
  have hp : Point w := ⟨hnw,h.flag.sing _ hw.1⟩
  have hq : Point v := ⟨hnv,h.pair.right _ hv.1⟩
  by_contra! hn
  have hsmall : (s \ G).card ≤ 6 := by
    have := Finset.card_sdiff_add_card_eq_card hG
    have := h.thirteen
    omega
  have he := small_equal h.pair.lowA hp ((supp_subset hw).trans
    ((used_inf_ker a G W).trans (Finset.sdiff_subset_sdiff h.active.le (Finset.Subset.refl _)))) hsmall
  have hf := small_equal h.pair.lowC hq ((supp_subset hv).trans
    ((used_inf_ker c G Z).trans (Finset.sdiff_subset_sdiff h.Z_full.le (Finset.Subset.refl _)))) hsmall
  have := h.pair.lowC _ hq
  exact h.six.law.rot.rot.no_shared_six h.six.two h.six.floor.rot.rot hq hp
    (by rw [hf] at this ⊢; omega) (hf.trans he.symm)

theorem line_off (hG : G ⊆ s) (ha : projDim a W G ≤ 2) (hd : Disjoint G H)
    (hh : 2 ≤ finrank F (shortened c (nextKernel x) s H)) : G.card ≤ 6 := by
  apply h.joint_line hG ha
  refine (projDim_mono _ h.right _).trans ?_
  have := hh.trans (Submodule.finrank_mono (le_inf (short_le _ _ _ _) (short_kernel hG hd)))
  have := projDim_add c (nextKernel x) G
  have := next_dim h.flag.first
  omega

theorem no_partition (hG : G ⊆ s) (hH : H ⊆ s) (hd : Disjoint G H)
    (ha : projDim a W G ≤ 2) (hb : projDim a W H ≤ 2)
    (hg : 2 ≤ finrank F (shortened c (nextKernel x) s G))
    (hh : 2 ≤ finrank F (shortened c (nextKernel x) s H)) : False := by
  have he := sum_of_shorts (next_dim h.flag.first) h.C_ker hd hg hh
  have hsub : s ⊆ G ∪ H := by
    intro i hi
    obtain ⟨v,hv,hn⟩ := mem_used.mp (h.Z_full.ge hi)
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp (he.le (h.right hv))
    by_contra hnot
    rw [Finset.mem_union,not_or] at hnot
    exact hn (by rw [map_add,(mem_short.mp hu).2 i hi hnot.1,(mem_short.mp hw).2 i hi hnot.2,zero_add])
  have := h.line_off hG ha hd hh
  have := h.line_off hH hb hd.symm hg
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have := h.thirteen
  omega

end SixCut

end
end OctonionRank.RankTwenty
