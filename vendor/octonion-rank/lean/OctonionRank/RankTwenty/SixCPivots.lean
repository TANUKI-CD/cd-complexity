module

public import OctonionRank.RankTwenty.SixPartition

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

omit [Infinite F] h in
theorem two_singles (gv : SingleC a c W x s i v) (gu : SingleC a c W x s j u)
    (he : c i u = 0) :
    2 ≤ finrank F (shortened c (nextKernel x) s (group a W i ∪ group a W j)) := by
  have hh := Submodule.finrank_mono (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (short_mono c (nextKernel x) s (show group a W j ⊆ group a W i ∪ group a W j
        from Finset.subset_union_right) gu.mem))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (short_mono c (nextKernel x) s Finset.subset_union_left gv.mem)))
  rwa [span_grow (gv.separate he),finrank_span_singleton gu.ne] at hh

theorem C_pivot_small (p : PivotsOn a c W (nextKernel x) s 3) (k : Fin 3) :
    projDim a W (lanes s (p.d k)) ≤ 1 := by
  have h₁ := h.C_lane_small p k
  by_contra! hne
  have hk : projDim a W (lanes s (p.d k)) = 2 := by omega
  obtain ⟨j,l,hkj,hkl,hjl⟩ := three_away k
  obtain ⟨hdj,v,gv,_⟩ := h.C_lane_extra p hkj hkl.symm hjl.symm hk
  obtain ⟨hdl,u,gu,hu⟩ := h.C_lane_extra p hkl hkj.symm hjl hk
  apply h.no_partition (lanes_sub _ _) ((Finset.union_subset (group_sub _ _ _)
    (group_sub _ _ _)).trans h.active.le) (Finset.disjoint_union_left.mpr ⟨hdj,hdl⟩).symm
    hk.le _ _ (two_singles gv gu hu)
  · exact (projDim_union_le _ _ _ _).trans (Nat.add_le_add
      (group_one_rank (h.active.ge gv.active)).le (group_one_rank (h.active.ge gu.active)).le)
  exact hk.ge.trans ((match_short_rank (p.mem k)).trans (projDim_le_dim _ _ _))

theorem C_at_most_three : matchDim a c W (nextKernel x) s ≤ 3 := by
  by_contra! ht
  rw [← h.active] at ht
  obtain ⟨p⟩ := pick_on (show 4 ≤ matchDim a c W (nextKernel x) (used a W) from ht)
  rw [h.active] at p
  let L (j : Fin 4) := group a W (p.p j)
  have hm (i j : Fin 4) (hne : i ≠ j) :
      2 ≤ finrank F (shortened c (nextKernel x) s (L i ∪ L j)) :=
    (p.pair_dim h.active.symm h.C_four i j hne).trans (projDim_le_dim _ _ _)
  have hr (i : Fin 4) : projDim a W (L i) = 1 := group_one_rank (h.active.ge (p.p i).property)
  have hs (i j : Fin 4) : L i ∪ L j ⊆ s :=
    (Finset.union_subset (group_sub _ _ _) (group_sub _ _ _)).trans h.active.le
  have hu (i j : Fin 4) : projDim a W (L i ∪ L j) ≤ 2 :=
    (projDim_union_le _ _ _ _).trans (Nat.add_le_add (hr i).le (hr j).le)
  have hd (i j : Fin 4) (hne : i ≠ j) : Disjoint (L i) (L j) := by
    apply (group_dichotomy _ _ _ _).resolve_left
    intro he
    have hg := hm i j hne
    change L i = L j at he
    rw [he,Finset.union_idempotent] at hg
    have := h.C_group_small (hr j).le
    omega
  refine h.no_partition (hs 0 1) (hs 2 3) ?_ (hu _ _) (hu _ _) (hm _ _ (by decide)) (hm _ _ (by decide))
  rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
  exact ⟨⟨hd _ _ (by decide),hd _ _ (by decide)⟩,hd _ _ (by decide),hd _ _ (by decide)⟩

theorem B_positive : 1 ≤ matchDim a b W (prevKernel z) s := by
  have := h.C_at_most_three
  have := h.four_matches
  omega

end SixCut

end
end OctonionRank.RankTwenty
