module

public import OctonionRank.RankTwenty.SixPairImage

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem group_same (hi : i ∈ group a W j) : group a W i = group a W j :=
  (group_dichotomy _ _ _ _).resolve_right fun hd =>
    Finset.disjoint_left.mp hd (group_self (group_sub _ _ _ hi)) hi

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem double_singles (gv : SingleC a c W x s i v) (gu : SingleC a c W x s j u)
    (hs : Disjoint (group a W i) (group a W j)) :
    ∃ w, DoubleC a c W Z x s i j w u := by
  obtain ⟨t,ht,hz⟩ := scale_same_coset h.right (by rw [h.pair.dimZ,next_dim h.flag.first])
    gu.mem.1 (h.single_out gu) gv.mem.1 (h.single_out gv)
  exact ⟨_,gv.scale ht,gu,hs,hz⟩

theorem B_on_C_line (hz : z ∉ Z) (g : SupportedB a b W z s i)
    (hc : 2 ≤ finrank F (shortened c (nextKernel x) s G))
    (hw : w ∈ W) (he : w ∈ (evaluate a G).ker) : a i w = 0 := by
  by_contra hn
  obtain ⟨v,hv,hv',hs⟩ := h.short_into_Z hc
  have hk : v ∈ (evaluate c (group a W i)).ker :=
    supp_disjoint.mp (Disjoint.mono_left hs (group_off hw he hn).symm)
  have hw' : zorn v w = 0 := h.six.law.rot.rot.disjoint
    (Disjoint.mono_left hs (supp_disjoint.mpr he).symm)
  exact hv' (regular_zero hz hv (center_of_plane h.flag (h.off_B g hv hk) hw hn hw'))

theorem pair_cover (hz : z ∉ Z) (g : SupportedB a b W z s i)
    (f : SupportedB a b W z s j) (hsep : Disjoint (group a W i) (group a W j))
    (hG : G ⊆ s) (hc : 2 ≤ finrank F (shortened c (nextKernel x) s G))
    (ha : projDim a W G ≤ 2) : G ⊆ group a W i ∪ group a W j := by
  have := projDim_add a W G
  have := h.flag.dim
  obtain ⟨w,hw,hn⟩ := exists_nonzero_of_dim (W := W ⊓ (evaluate a G).ker) (by omega)
  apply Finset.Subset.trans _ (h.B_secant hz g f hsep hw.1 hn
    (h.B_on_C_line hz g hc hw.1 hw.2) (h.B_on_C_line hz f hc hw.1 hw.2))
  exact fun _ hi => Finset.mem_sdiff.mpr ⟨hG hi,notMem_supp.mpr (mem_evaluate_ker.mp hw.2 _ hi)⟩

omit [Infinite F] h in
theorem single_from_cover (hi : i ∈ used a W) (hj : j ∈ used a W)
    (hsep : Disjoint (group a W i) (group a W j))
    (hd : d ∈ multiplierSpace a c W (nextKernel x) s)
    (hr : projDim a W (lanes s d) = 2)
    (hs : lanes s d ⊆ group a W i ∪ group a W j) :
    ∃ k v, SingleC a c W x s k v ∧ group a W k = group a W i := by
  obtain ⟨w,hw,hn,h₀⟩ := separate_groups hi hj hsep
  obtain ⟨v,hv,hf⟩ := fit_exists hd hw
  have hl : ∃ k ∈ lanes s d, k ∈ group a W i := by
    by_contra! he
    have hh : lanes s d ⊆ group a W j := fun _ hk =>
      (Finset.mem_union.mp (hs hk)).resolve_left (he _ hk)
    have := projDim_sub a W hh
    rw [hr,group_one_rank hj] at this
    omega
  obtain ⟨k,hk,hg⟩ := hl
  have hm := lanes_sub _ _ hk
  refine ⟨k,v,⟨hm,?_,?_⟩,group_same hg⟩
  · unfold liftC
    rw [group_same hg]
    apply mem_short.mpr
    refine ⟨hv,fun l hl hn' => ?_⟩
    by_cases hh : l ∈ lanes s d
    · have hj' := (Finset.mem_union.mp (hs hh)).resolve_left hn'
      rw [fits_iff.mp hf l hl,group_kill hw h₀ hj',mul_zero]
    exact (mem_short.mp (hf.short hv)).2 l hl hh
  rw [fits_iff.mp hf k hm]
  exact mul_ne_zero (mem_lanes.mp hk).2
    (mem_supp.mp (group_subset_supp hw (mem_supp.mpr hn) hg))

theorem pair_double (hz : z ∉ Z) (g : SupportedB a b W z s i)
    (f : SupportedB a b W z s j) (hsep : Disjoint (group a W i) (group a W j))
    (p : PivotsOn a c W (nextKernel x) s 2) : ∃ k l v u, DoubleC a c W Z x s k l v u := by
  by_cases hs : ∀ k, projDim a W (lanes s (p.d k)) ≤ 1
  · obtain ⟨_,_,hh⟩ := h.double_of_pivots p hs
    exact ⟨_,_,_,_,hh⟩
  push Not at hs
  obtain ⟨k,hk⟩ := hs
  have hr := le_antisymm (h.pair_pivot hz g f hsep p k) hk
  have hc := h.pair_cover hz g f hsep (lanes_sub s (p.d k))
    (hr.ge.trans ((match_short_rank (p.mem k)).trans (projDim_le_dim _ _ _))) hr.le
  obtain ⟨k₁,v₁,g₁,h₁⟩ := single_from_cover g.active f.active hsep (p.mem k) hr hc
  obtain ⟨k₂,v₂,g₂,h₂⟩ := single_from_cover f.active g.active hsep.symm (p.mem k) hr
    (by rwa [Finset.union_comm])
  obtain ⟨_,hh⟩ := h.double_singles g₁ g₂ (by rwa [h₁,h₂])
  exact ⟨_,_,_,_,hh⟩


end SixCut

end
end OctonionRank.RankTwenty
