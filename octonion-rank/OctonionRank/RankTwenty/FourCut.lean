module

public import OctonionRank.RankTwenty.FourDisjoint

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


structure FourCut (a b c : Factors F) (x z : Vec 8 F) (I s : LabelSet)
    (W : Space F) : Prop extends InnerCut a b c x z I s W where
  four : Four a b c x I

theorem Four.at_label [IsAlgClosed F] (h : Four a b c x I) (hi : i ∈ I) :
    ∃ z, FourCut a b c x z I (I \ group a (prevKernel x) i) (cutRow a (prevKernel x) i) := by
  have ha := h.A_full.ge hi
  have hd := cutRow_dim ha
  rw [prev_dim h.base] at hd
  obtain ⟨z,f⟩ := nullFlag_of_prev h.base (show cutRow a (prevKernel x) i ≤ prevKernel x
    from inf_le_left) (by omega)
  have he := used_group_cut ha
  rw [group_ker_eq ha,h.A_full] at he
  exact ⟨z,h.inner f he,h⟩

namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


omit [IsAlgClosed F] in
theorem holes : (I \ s).card + s.card = 15 :=
  (Finset.card_sdiff_add_card_eq_card h.sub).trans h.four.card

theorem eleven : 11 ≤ s.card := by
  rw [← h.active]
  exact h.whole.law.weight_three h.two h.flag.sing h.flag.dim

theorem rankC : localRank c s = 8 := by
  obtain ⟨hl,hh⟩ := h.flag.rankC h.whole.law h.active.le
  have := localRank_le8 c s
  by_contra hn
  have hz := mem_next.mpr h.flag.product
  have hs : supp c z ⊆ I \ s := Finset.subset_sdiff.mpr
    ⟨h.four.C_supp hz,supp_disjoint.mpr (hh.mp (by omega))⟩
  have := (h.four.C_six hz h.flag.last.1).trans (Finset.card_le_card hs)
  have := h.holes
  have := h.eleven
  omega

theorem Cker : (evaluate c s).ker = ⊥ := by
  have := h.rankC
  have := localRank_add8 c s
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem Cdim : projDim c (nextKernel x) s = 4 :=
  (projDim_of_ker h.Cker _).trans (next_dim h.whole.base)

theorem total :
    30 ≤ matchDim a b W (prevKernel z) s + matchDim a c W (nextKernel x) s + 2*s.card := by
  have hh := h.flag.koszul h.whole.law h.two h.active
  rw [h.rankB,h.rankC] at hh
  omega

theorem Bmax : matchDim a b W (prevKernel z) s ≤ 3 :=
  (matchDim_proj b _ h.active).trans h.Bdim.le

theorem Cmax : matchDim a c W (nextKernel x) s ≤ 4 :=
  (matchDim_proj c _ h.active).trans h.Cdim.le

theorem twelve : 12 ≤ s.card := by
  have := h.total
  have := h.Bmax
  have := h.Cmax
  omega

theorem line (hg : G ⊆ s) (hr : projDim a W G ≤ 2) : G.card + 6 ≤ s.card := by
  have hh := projDim_add a W G
  rw [h.flag.dim] at hh
  obtain ⟨w,hw,hn⟩ := exists_nonzero_of_dim (W := W ⊓ (evaluate a G).ker) (by omega)
  have hs : supp a w ⊆ s \ G := fun _ hi => Finset.mem_sdiff.mpr
    ⟨h.active.le (supp_subset hw.1 hi),fun he => mem_supp.mp hi (mem_evaluate_ker.mp hw.2 _ he)⟩
  have := (h.four.A_six (h.flag.left hw.1) hn).trans (Finset.card_le_card hs)
  have := Finset.card_sdiff_add_card_eq_card hg
  omega

omit [IsAlgClosed F] in
theorem C_supp (hv : v ∈ shortened c (nextKernel x) s G) :
    supp c v ⊆ (I \ s) ∪ G := by
  intro i hi
  by_cases h' : i ∈ s
  · exact Finset.mem_union_right _ (short_local hv (Finset.mem_inter.mpr ⟨hi,h'⟩))
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h.four.C_supp hv.1 hi,h'⟩)

omit [IsAlgClosed F] in
theorem C_used (G : LabelSet) : used c (shortened c (nextKernel x) s G) ⊆ (I \ s) ∪ G := by
  intro i hi
  obtain ⟨v,hv,hn⟩ := mem_used.mp hi
  exact h.C_supp hv (mem_supp.mpr hn)

end FourCut

end
end OctonionRank.RankTwenty
