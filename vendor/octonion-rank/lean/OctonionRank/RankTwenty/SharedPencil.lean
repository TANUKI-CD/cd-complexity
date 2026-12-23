module

public import OctonionRank.RankTwenty.SharedMatch

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem group_cover_small (p : PivotsOn a b W P I 4) (hs : used a W = I)
    (hd : projDim b P I = 4) (hl : I ⊆ used b P) : (groups a W).card ≤ 4 := by
  have hfull : P ≤ shortened b P I p.allLanes := by
    have hh := p.selected_dim p.allLanes Finset.univ (fun j _ => p.allLanes_sub j)
    rw [Finset.card_univ,Fintype.card_fin] at hh
    have he := Submodule.eq_of_le_of_finrank_le
      (Submodule.map_mono (f := evaluate b I) (short_le b P I p.allLanes)) (hd.le.trans hh)
    intro v hv
    exact mem_short.mpr ⟨hv,fun i hi hn => (mem_short_map.mp
      (he.ge (Submodule.mem_map_of_mem hv))).2 ⟨i,hi⟩ hn⟩
  have hsub : groups a W ⊆ Finset.univ.image (fun j => group a W (p.p j)) := by
    intro G hG
    obtain ⟨i,hi,rfl⟩ := mem_groups.mp hG
    have hp := used_shortened _ _ _ _
      (Finset.mem_inter.mpr ⟨used_mono hfull (hl (hs.le hi)),hs.le hi⟩)
    obtain ⟨j,hj,hji⟩ := Finset.mem_biUnion.mp hp
    refine Finset.mem_image.mpr ⟨j,hj,(group_dichotomy _ _ _ _).resolve_right ?_⟩
    intro he
    exact Finset.disjoint_left.mp he (p.lanes_group hs.symm hd j hji) (group_self hi)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem four_groups_big (hh : (groups a W).card ≤ 4) (hs : (used a W).card = 13) :
    ∃ i ∈ used a W, 4 ≤ (group a W i).card := by
  by_contra! he
  have hu : ∑ G ∈ groups a W, G.card ≤ ∑ _G ∈ groups a W, 3 := by
    apply Finset.sum_le_sum
    intro G hG
    obtain ⟨i,hi,rfl⟩ := mem_groups.mp hG
    exact Nat.le_of_lt_succ (he i hi)
  rw [groups_card,Finset.sum_const,smul_eq_mul] at hu
  omega

theorem weight_after_big (hm : Lower a 6) (hs : Singular W) (hd : finrank F W = 3)
    (hc : (used a W).card = 13) (hfour : (groups a W).card ≤ 4)
    (hi : i ∈ used a W) (hb : 4 ≤ (group a W i).card)
    (hw : w ∈ W ⊓ (a i).ker) (hn : w ≠ 0)
    (hj : j ∈ used a (W ⊓ (a i).ker)) (hz : a j w = 0) : (supp a w).card = 6 := by
  let G := group a W i
  let H := group a W j
  have hj' : j ∈ used a W := used_mono inf_le_left hj
  have hg : G ∈ groups a W := mem_groups.mpr ⟨i,hi,rfl⟩
  have he : H ∈ groups a W := mem_groups.mpr ⟨j,hj',rfl⟩
  have hne : H ≠ G := by
    intro hh
    have hji : j ∈ G := hh.le (group_self hj')
    obtain ⟨u,hu,hu'⟩ := mem_used.mp hj
    exact hu' (group_kill hu.1 hu.2 hji)
  let T := ((groups a W).erase G).erase H
  have ht : T.card ≤ 2 := by
    unfold T
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne,he⟩),Finset.card_erase_of_mem hg]
    omega
  have hl : supp a w ⊆ T.biUnion (fun U => U) := by
    intro l hl
    have hm := supp_subset hw.1 hl
    have h₁ : group a W l ≠ G := fun h => mem_supp.mp hl
      (group_kill hw.1 hw.2 (h.le (group_self hm)))
    have h₂ : group a W l ≠ H := fun h => mem_supp.mp hl
      (group_kill hw.1 hz (h.le (group_self hm)))
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_erase.mpr ⟨h₂,Finset.mem_erase.mpr
      ⟨h₁,mem_groups.mpr ⟨l,hm,rfl⟩⟩⟩,group_self hm⟩
  have hT : ∑ U ∈ T, U.card ≤ ∑ _U ∈ T, 3 := by
    apply Finset.sum_le_sum
    intro U hu
    obtain ⟨hne',hU⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hu).2
    have hh := groups_disjoint hU hg hne'
    obtain ⟨l,_,rfl⟩ := mem_groups.mp hU
    have hpair := hm.group_pair hs hd l i
    rw [Finset.card_union_of_disjoint hh] at hpair
    change (group a W l).card ≤ 3
    change (group a W l).card + (group a W i).card + 6 ≤ _ at hpair
    omega
  rw [Finset.sum_const,smul_eq_mul] at hT
  have := (Finset.card_le_card hl).trans (Finset.card_biUnion_le.trans hT)
  have := hm w ⟨hn,hs _ hw.1⟩
  omega

end
end OctonionRank.RankTwenty
