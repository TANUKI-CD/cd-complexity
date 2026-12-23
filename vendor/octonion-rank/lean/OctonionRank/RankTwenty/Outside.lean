module

public import OctonionRank.RankTwenty.EightReduction

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- If the fan is not contained in Q, some single group has a lift
outside Q. This is a useful dimension-only form of block splitting. -/
theorem Side.outside {Q : Space F} (h : Side a b W P) (hk : (evaluate b (used a W)).ker ≤ Q)
    (hn : ¬P ≤ Q) :
    ∃ G ∈ live a b W P, ∃ u ∈ (evaluate b (used a W \ G)).ker, u ∉ Q := by
  by_contra! hh
  have hm (G : LabelSet) (hg : G ∈ groups a W) : (evaluate b (used a W \ G)).ker ≤ P ⊓ Q := by
    refine le_inf (h.block _ hg).inside ?_
    by_cases hG : G ∈ live a b W P
    · exact fun v hv => hh G hG v hv
    have ht := (h.block _ hg).ker_dim
    have hz : projDim b P G = 0 :=
      Nat.eq_zero_of_not_pos fun hp => hG (mem_live.mpr ⟨hg,hp⟩)
    have he := Submodule.eq_of_le_of_finrank_le (ker_mono b (Finset.sdiff_subset
      (s := used a W) (t := G))) (by omega)
    exact he.ge.trans hk
  have hi (G : LabelSet) (hg : G ∈ groups a W) :
      blockImage b (used a W) G = (P ⊓ Q).map (evaluate b G) :=
    le_antisymm (Submodule.map_mono (hm G hg))
      ((Submodule.map_mono inf_le_left).trans (h.block _ hg).image.ge)
  have hfull (G : LabelSet) (hg : G ∈ groups a W) : FullBlock b (P ⊓ Q) (used a W) G :=
    ⟨groups_sub hg,hm G hg,hi G hg⟩
  have he : projDim b (P ⊓ Q) (used a W) = projDim b P (used a W) := by
    have hu := fullBlocks_sum hfull (Finset.Subset.refl _)
    have hu' := fullBlocks_sum h.block (Finset.Subset.refl _)
    rw [groups_union] at hu hu'
    rw [hu,hu']
    apply Finset.sum_congr rfl
    intro G hg
    rw [projDim,projDim,← hi G hg,(h.block _ hg).image]
  have hi' : P ⊓ Q ⊓ (evaluate b (used a W)).ker = P ⊓ (evaluate b (used a W)).ker := by
    rw [inf_assoc,inf_eq_right.mpr hk]
  have hl := projDim_add b (P ⊓ Q) (used a W)
  rw [hi',he,projDim_add] at hl
  exact hn ((Submodule.eq_of_le_of_finrank_le inf_le_left hl.le).ge.trans inf_le_right)

theorem weighted_two {w : G → F} (hw : ∀ i, w i ≠ 0)
    (he : weighted w (evaluate a G u) (evaluate c G z) = 0)
    {i : Labels} (hi : i ∈ G) (hu : a i u ≠ 0) (hz : c i z ≠ 0) :
    ∃ j ∈ G, j ≠ i ∧ a j u ≠ 0 ∧ c j z ≠ 0 := by
  by_contra! hh
  let t : G := ⟨i,hi⟩
  rw [weighted_apply, Finset.sum_eq_single t] at he
  · exact mul_ne_zero (mul_ne_zero (hw t) hu) hz he
  · intro j _ hn
    have hne : j.val ≠ i := fun eq => hn (Subtype.ext eq)
    by_cases ha : a j u = 0
    · change _ * a j u * c j z = 0
      rw [ha,mul_zero,zero_mul]
    change _ * a j u * c j z = 0
    rw [hh j j.property hne ha,mul_zero]
  · simp

theorem disjoint_of_no_overlap (h : ∀ i, a i u ≠ 0 → c i z = 0) :
    Disjoint (supp a u) (supp c z) :=
  Finset.disjoint_left.mpr fun i hi hj => mem_supp.mp hj (h i (mem_supp.mp hi))

theorem subset_two {i j : Labels} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    2 ≤ s.card :=
  Finset.one_lt_card.mpr ⟨i,hi,j,hj,hne⟩

theorem no_omit {J : LabelSet} (hs : s ⊆ I) (hc : I.card ≤ s.card + 1)
    {i : Labels} (hi : i ∈ I) (hn : i ∉ s) (hj : J ⊆ I) (hd : i ∉ J) : J ⊆ s := by
  intro j hj'
  by_contra h
  have hh := subset_two (Finset.mem_sdiff.mpr ⟨hi,hn⟩) (Finset.mem_sdiff.mpr ⟨hj hj',h⟩)
    (fun he => hd (he.symm ▸ hj'))
  have := Finset.card_sdiff_add_card_eq_card hs
  omega

theorem unique_omit (hs : s ⊆ I) (hc : I.card ≤ s.card + 1)
    {i j : Labels} (hi : i ∈ I) (hn : i ∉ s) (hj : j ∈ I) (hd : j ∉ s) : i = j := by
  by_contra h
  have hh := subset_two (Finset.mem_sdiff.mpr ⟨hi,hn⟩) (Finset.mem_sdiff.mpr ⟨hj,hd⟩) h
  have := Finset.card_sdiff_add_card_eq_card hs
  omega

end
end OctonionRank.RankTwenty
