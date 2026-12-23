module

public import OctonionRank.RankTwenty.DiagonalBlocks

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {D₀ : s → F} {L : Submodule F (s → F)}


theorem sample_groups (h : ∀ G ∈ groups c W, G.card ≤ 3) :
    ∃ H ⊆ used c W, 2 * (used c W).card ≤ 3 * H.card ∧
      ∀ G ∈ groups c W, (H ∩ G).card ≤ 2 := by
  choose B hB hd using fun G : LabelSet =>
    Finset.exists_subset_card_eq (s := G) (min_le_left G.card 2)
  let H := (groups c W).biUnion B
  have hpw : (↑(groups c W) : Set LabelSet).PairwiseDisjoint B := fun G hg J hj hn =>
    (groups_disjoint hg hj hn).mono (hB _) (hB _)
  refine ⟨H,?_,?_,?_⟩
  · intro i hi
    obtain ⟨G,hg,h₁⟩ := Finset.mem_biUnion.mp hi
    exact groups_sub hg (hB _ h₁)
  · unfold H
    rw [Finset.card_biUnion hpw,← groups_card,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro G hg
    rw [hd]
    have := h G hg
    omega
  intro G hg
  have hh : H ∩ G ⊆ B G := by
    intro i hi
    obtain ⟨hi,hg'⟩ := Finset.mem_inter.mp hi
    obtain ⟨J,hj,h₁⟩ := Finset.mem_biUnion.mp hi
    by_cases he : J = G
    · exact he ▸ h₁
    exact (Finset.disjoint_left.mp (groups_disjoint hg hj (Ne.symm he)) hg' (hB J h₁)).elim
  exact (Finset.card_le_card hh).trans ((hd G).le.trans (min_le_right _ _))

theorem simple_pair_separate (ha : G ⊆ used a P)
    (hs : ∀ i ∈ G, group a P i = {i}) (hc : G.card ≤ 2) (hi : i ∈ G) :
    ∃ v ∈ P, a i v ≠ 0 ∧ ∀ j ∈ G, j ≠ i → a j v = 0 := by
  rcases (G.erase i).eq_empty_or_nonempty with he|hn
  · obtain ⟨v,hv,hm⟩ := mem_used.mp (ha hi)
    exact ⟨v,hv,hm,fun j hj hn =>
      (Finset.notMem_empty j (he.le (Finset.mem_erase.mpr ⟨hn,hj⟩))).elim⟩
  have hd : (G.erase i).card = 1 := by
    have := Finset.card_pos.mpr hn
    rw [Finset.card_erase_of_mem hi] at this ⊢
    omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hd
  obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp (hj.ge (Finset.mem_singleton_self _))
  have hdis : Disjoint (group a P i) (group a P j) := by
    rw [hs i hi,hs j hj']
    simp [Ne.symm hji]
  obtain ⟨v,hv,hm,hk⟩ := separate_groups (ha hi) (ha hj') hdis
  refine ⟨v,hv,hm,fun k hk' hki => ?_⟩
  rwa [Finset.mem_singleton.mp (hj.le (Finset.mem_erase.mpr ⟨hki,hk'⟩))]

theorem stable_bound (hc : used c W = s) (ha : s ⊆ used a P)
    (hs : ∀ i ∈ s, group a P i = {i}) (hb : ∀ G ∈ groups c W, G.card ≤ 3)
    (hl : P.map (evaluate a s) ≤ L) (ht : ∀ f ∈ L, diagonalMap D₀ f ∈ L)
    (he : ∀ i j : s, D₀ j = D₀ i → (j : Labels) ∈ group c W i) :
    2 * s.card ≤ 3 * finrank F L := by
  obtain ⟨H,hH,h₂,h₁⟩ := sample_groups hb
  rw [hc] at hH h₂
  refine h₂.trans (Nat.mul_le_mul_left _ (diagonal_bound ht hH ?_))
  intro i hi
  have hg : group c W i ∈ groups c W := mem_groups.mpr ⟨i,hc.ge i.property,rfl⟩
  obtain ⟨v,hv,hn,hz⟩ := simple_pair_separate
    (Finset.inter_subset_left.trans (hH.trans ha)) (fun j hj => hs j (hH (Finset.mem_inter.mp hj).1))
    (h₁ _ hg) (Finset.mem_inter.mpr ⟨hi,group_self (hc.ge i.property)⟩)
  exact ⟨evaluate a s v,hl (Submodule.mem_map_of_mem hv),hn,fun j hj hji hh =>
    hz _ (Finset.mem_inter.mpr ⟨hj,he i j hh⟩) (fun h => hji (Subtype.ext h))⟩


end
end OctonionRank.RankTwenty
