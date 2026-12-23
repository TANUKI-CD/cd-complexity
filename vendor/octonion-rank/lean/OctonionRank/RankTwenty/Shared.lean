module

public import OctonionRank.RankTwenty.FitFrame

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem Six.notin (h : Six a b c x I) : x ∉ cutBy b I := by
  intro hm
  have hx := cutBy_mem.mp hm
  rw [h.supp_eq] at hx
  have hh : Iᶜ = ∅ := Finset.eq_empty_of_forall_notMem fun _ hi => Finset.mem_compl.mp hi (hx hi)
  have := h.six
  rw [hh,Finset.card_empty] at this
  omega

theorem Six.of_silent (h : Six a b c x I) (hz : Point z) (hs : z ∈ (evaluate c I).ker) :
    Six b c a z I := by
  refine ⟨h.law.rot,h.two,h.floor.rot,hz,?_,h.card⟩
  exact Finset.eq_of_subset_of_card_le (supp_ker_subset hs)
    (h.six.le.trans (h.floor.third _ hz))

theorem Six.same_ker [Infinite F] (h : Six a b c x I) (hf : Six b c a z I) :
    NullFlag (cutBy a I) x z :=
  ⟨h.point,hf.point,h.left,hf.right,h.dimW⟩

theorem Six.full_pair [Infinite F] (h : Six a b c x I) :
    ShortPair a c (cutBy a I) (cutBy c I) I I := by
  have hh := h.paired
  rwa [h.full] at hh

theorem ShortPair.flip (h : ShortPair a c W Z I I) (hc : used c Z = I) :
    ShortPair c a Z W I I :=
  ⟨h.right,h.left,h.dimZ,h.dimW,hc,Finset.Subset.refl _,h.active.le,h.card,
    h.lowC,h.lowA,h.twoC,h.twoA⟩

structure Shared (a b c : Factors F) (x z : Vec 8 F) (I : LabelSet)
    (W Y Z : Space F) : Prop where
  first : Six a b c x I
  second : Six b c a z I
  Wdef : cutBy a I = W
  Ydef : cutBy b I = Y
  Zdef : cutBy c I = Z

namespace Shared
variable [Infinite F] (h : Shared a b c x z I W Y Z)
include h

theorem flag : NullFlag W x z := h.Wdef ▸ h.first.same_ker h.second

theorem cy : SixCut a b c x z I I W Z :=
  ⟨h.first,h.Wdef,h.Zdef,by rw [← h.Wdef,h.first.full],h.flag⟩

theorem cz : ∃ t, SixCut b c a z t I I Y W := by
  obtain ⟨t,ht⟩ := h.second.cut
  rw [h.second.full,h.Ydef,h.Wdef] at ht
  exact ⟨t,ht⟩

theorem pair : ShortPair a b W Y I I := by
  have hh := h.second.full_pair.flip h.second.full_both.2
  rwa [h.Wdef,h.Ydef] at hh

theorem second_full : used b Y = I := by rw [← h.Ydef,h.second.full]

theorem third_full : used c Z = I := by rw [← h.Zdef,h.first.full_both.2]

omit [Infinite F] in
theorem left : Y ≤ prevKernel z := h.Ydef.ge.trans h.second.left

omit [Infinite F] in
theorem outside : x ∉ Y := fun hh => h.first.notin (h.Ydef.ge hh)

omit [Infinite F] in
theorem z_out : z ∉ Z := fun hh => h.second.notin (h.Zdef.ge hh)

theorem rankC : localRank c I = 7 :=
  (h.flag.rankC h.first.law h.cy.active.le).2.mpr h.second.silent

theorem rankA : localRank a I = 8 := by
  by_contra he
  have := localRank_add8 a I
  obtain ⟨t,ht,hn⟩ := exists_nonzero_of_dim (W := (evaluate a I).ker) (by omega)
  have ht₁ : Y ≤ nextKernel t := h.first.law.rot.commonC (ker_mono _ h.second_full.le ht)
  have ht₂ : Z ≤ prevKernel t := h.first.law.rot.rot.commonB (ker_mono _ h.third_full.le ht)
  have hz := common_zero h.pair.right (by rw [h.pair.dimZ]; decide)
    (mem_N_iff.mpr h.left) (mem_P_iff.mpr ht₁)
  have hx := common_zero h.cy.pair.right (by rw [h.cy.pair.dimZ]; decide)
    (mem_N_iff.mpr ht₂) (mem_P_iff.mpr h.cy.right)
  have hw : t ∈ W := by rw [h.flag.space]; exact ⟨hx,hz⟩
  have hs := (supp_subset hw).trans h.cy.active.le
  have hdis := supp_disjoint.mpr ht
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6)
    (h.pair.lowA _ ⟨hn,h.pair.left _ hw⟩))
  exact Finset.disjoint_left.mp hdis hj (hs hj)

theorem B_space : Y.map (evaluate b I) = (prevKernel z).map (evaluate b I) :=
  Submodule.eq_of_le_of_finrank_le (Submodule.map_mono h.left) (h.cy.Bdim.le.trans h.pair.dim.ge)

theorem C_space : Z.map (evaluate c I) = (nextKernel x).map (evaluate c I) := by
  apply Submodule.eq_of_le_of_finrank_le (Submodule.map_mono h.cy.right)
  change projDim c _ _ ≤ projDim c _ _
  have := h.cy.Cdim
  have := h.rankC
  rw [h.cy.pair.dim]
  omega

theorem either_match : 0 < matchDim a b W Y I ∨ 0 < matchDim a c W Z I := by
  have hh := h.cy.lower
  rw [h.rankC,h.first.card] at hh
  unfold matchDim multiplierSpace at hh ⊢
  rw [← h.B_space,← h.C_space] at hh
  omega

end Shared

end
end OctonionRank.RankTwenty
