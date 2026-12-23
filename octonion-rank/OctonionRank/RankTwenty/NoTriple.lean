module

public import OctonionRank.RankTwenty.TriConflict

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

namespace Five
variable (h : Five a b c x I)
include h


variable [Infinite F]

theorem twelve (hw : W ≤ prevKernel x) (hd : finrank F W = 3) :
    12 ≤ (used a W).card := by
  obtain ⟨z,f⟩ := nullFlag_of_prev h.base hw hd
  have := h.law.weight_three h.two f.sing hd
  by_contra! hh
  obtain ⟨Z,hz,hdz⟩ := h.spaceZ
  have ht : TriCut a b c x z I (used a W) W Z :=
    ⟨⟨h.toSilentFour,h.two,f,rfl⟩,h.card,by omega,hz,hdz⟩
  exact ht.impossible

theorem no_triple (hg : G ⊆ I) (hr : projDim a (prevKernel x) G ≤ 1) :
    G.card ≤ 2 := by
  have hd := projDim_add a (prevKernel x) G
  rw [prev_dim h.base] at hd
  obtain ⟨W,hw,hdw⟩ := choose_space (d := 3) (prevKernel x ⊓ (evaluate a G).ker) (by omega)
  have := projDim_bound h.active hg ((h.twelve (hw.trans inf_le_left) hdw).trans
    (Finset.card_le_card (used_mono hw)))
  have := h.card
  omega

theorem Z_weight (hv : v ∈ cutBy c I) (hn : v ≠ 0) : 5 ≤ (supp c v).card := by
  have hs := cutBy_mem.mp hv
  have ht := h.H_point (h.shortC hv) (Finset.inter_eq_left.mpr hs)
  have := h.H_lower (Finset.Subset.refl _) hn (h.shortC hv)
  have := h.law.rot.rot.weight hn
  by_contra! hl
  have := h.no_triple hs (by omega)
  omega

omit [Infinite F] in
theorem Z_meet (hw : W ≤ nextKernel x) (hd : 2 ≤ finrank F W) :
    ∃ v ∈ W, v ∈ cutBy c I ∧ v ≠ 0 := by
  obtain ⟨Z,hz,hdz⟩ := h.spaceZ
  have hh := dim_inf_in hw (hz.trans h.shortC)
  rw [next_dim h.base] at hh
  obtain ⟨v,hv,hn⟩ := exists_nonzero_of_dim (W := W ⊓ Z) (by omega)
  exact ⟨_,hv.1,hz hv.2,hn⟩

theorem line_weight (hw : W ≤ nextKernel x) (hd : 2 ≤ finrank F W)
    (hs : used c W ∩ I ⊆ G) : 5 ≤ G.card := by
  obtain ⟨v,hv,hm,hn⟩ := h.Z_meet hw hd
  exact (h.Z_weight hm hn).trans (Finset.card_le_card ((Finset.subset_inter
    (supp_subset hv) (cutBy_mem.mp hm)).trans hs))

theorem line_tangent (hw : W ≤ nextKernel x) (hd : 2 ≤ finrank F W)
    (hs : used c W ∩ I ⊆ G) (hg : 6 ≤ G.card) : 4 ≤ projDim b (tangent x) G := by
  obtain ⟨v,hv,hm,hn⟩ := h.Z_meet hw hd
  have hl := (Finset.subset_inter (supp_subset hv) (cutBy_mem.mp hm)).trans hs
  have hv' : Point v := ⟨hn,next_singular h.base.1 _ (hw hv)⟩
  by_contra! hh
  have ht := projDim_add b (tangent x) G
  rw [tangent_dim h.base.1] at ht
  have he : tangent x ⊓ (evaluate b G).ker = prevKernel v :=
    Submodule.eq_of_le_of_finrank_le (inf_le_right.trans (h.law.ker_suppC hl))
      (by rw [prev_dim hv']; omega)
  have hB := h.law.rot.four_fourteen h.two _ (prev_singular hn) (prev_dim hv')
  have hu := used_ker_subset (a := b) (he.ge.trans inf_le_right)
  have := Finset.card_le_card hu
  have := card19 G
  omega

end Five

end
end OctonionRank.RankTwenty
