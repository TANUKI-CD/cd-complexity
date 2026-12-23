module

public import OctonionRank.RankTwenty.SixGroups

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem card_inter_ge (hs : s ⊆ I) (hg : G ⊆ I) :
    s.card + G.card ≤ I.card + (s ∩ G).card := by
  rw [← Finset.card_union_add_card_inter]
  exact Nat.add_le_add_right (Finset.card_le_card (Finset.union_subset hs hg)) _

theorem weighted_four (L : Fin 4 → LabelSet) (J : LabelSet)
    (hc : s ⊆ Finset.univ.biUnion L)
    (hh : ∀ i, 2 * (L i).card + (L i ∩ J).card ≤ 6) :
    2 * s.card + (s ∩ J).card ≤ 24 := by
  have hm : s ∩ J ⊆ Finset.univ.biUnion (fun i => L i ∩ J) := by
    intro k hk
    obtain ⟨hk,hj⟩ := Finset.mem_inter.mp hk
    obtain ⟨i,hi,hki⟩ := Finset.mem_biUnion.mp (hc hk)
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_inter.mpr ⟨hki,hj⟩⟩
  have h₁ := (Finset.card_le_card hc).trans Finset.card_biUnion_le
  have h₂ := (Finset.card_le_card hm).trans Finset.card_biUnion_le
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 h₁) h₂).trans ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum (fun i _ => hh i)).trans (by simp)

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem twelve_overlap (hn : s.card = 12) : 11 ≤ (used c Z ∩ s).card := by
  have hh := h.six.twelve_both.2
  rw [h.Zdef] at hh
  have := card_inter_ge h.pair.other h.sub
  have := h.six.card
  omega

theorem twelve_total_four (hn : s.card = 12) (p : PivotsOn a c W (nextKernel x) s 4)
    (hw : w ∈ W) (h₀ : ∀ i, SupportedB a b W z s i → a i w = 0) : w = 0 := by
  have hd : projDim c (nextKernel x) s = 4 := by
    have := h.twelve_C_full hn
    have := h.Cdim
    omega
  have hfull : nextKernel x ≤ shortened c (nextKernel x) s p.allLanes :=
    (Submodule.eq_of_le_of_finrank_le (short_le _ _ _ _)
      ((next_dim h.flag.first).le.trans p.allLanes_rank)).ge
  let L (k : Fin 4) := group a W (p.p k)
  have hc : used c Z ∩ s ⊆ Finset.univ.biUnion L := by
    intro l hl
    have hm := used_shortened _ _ _ _
      (used_restrict_mono c (h.right.trans hfull) s hl)
    obtain ⟨j,hj,hjl⟩ := Finset.mem_biUnion.mp hm
    exact Finset.mem_biUnion.mpr ⟨j,hj,p.lanes_group h.active.symm hd j hjl⟩
  have hle (k : Fin 4) : 2 * (L k).card + (L k ∩ supp a w).card ≤ 6 := by
    obtain ⟨hb,hb'⟩ := h.twelve_group hn (h.active.ge (p.p k).property)
    change (L k).card ≤ 3 at hb
    by_cases hl : 3 ≤ (L k).card
    · have he : L k ∩ supp a w = ∅ := Finset.eq_empty_of_forall_notMem fun _ hm =>
        let h' := Finset.mem_inter.mp hm
        mem_supp.mp h'.2 (group_kill hw (h₀ _ (hb' hl)) h'.1)
      rw [he,Finset.card_empty]
      omega
    have := Finset.card_le_card (show L k ∩ supp a w ⊆ L k from Finset.inter_subset_left)
    omega
  by_contra hnw
  have := weighted_four L (supp a w) hc hle
  have := h.twelve_overlap hn
  have := card_inter_ge (show used c Z ∩ s ⊆ s from Finset.inter_subset_right)
    ((supp_subset hw).trans h.active.le)
  have := h.pair.lowA w ⟨hnw,h.flag.sing _ hw⟩
  omega

theorem twelve_total (hn : s.card = 12)
    (hw : w ∈ W) (h₀ : ∀ i, SupportedB a b W z s i → a i w = 0) : w = 0 := by
  by_cases ht : 3 ≤ matchDim a b W (prevKernel z) s
  · rw [← h.active] at ht
    obtain ⟨p⟩ := pick_on ht
    rw [h.active] at p
    exact h.B_pivot_zero p hw (fun i => h₀ _ (h.B_pivot p i))
  have hc : 4 ≤ matchDim a c W (nextKernel x) s := by
    have := h.lower
    have := h.twelve_C_full hn
    omega
  rw [← h.active] at hc
  obtain ⟨p⟩ := pick_on hc
  rw [h.active] at p
  exact h.twelve_total_four hn p hw h₀

end SixCut

end
end OctonionRank.RankTwenty
