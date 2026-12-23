module

public import OctonionRank.RankTwenty.FiveTarget

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem ker_single (a : Factors F) (i : Labels) : (evaluate a {i}).ker = (a i).ker := by
  ext w
  rw [mem_evaluate_ker,mem_ker]
  simp

theorem projDim_single (hi : i ∈ used a W) : projDim a W {i} = 1 := by
  have := projDim_le_card a W {i}
  rw [Finset.card_singleton] at this
  exact le_antisymm this (projDim_pos.mpr ⟨i,Finset.mem_singleton_self _,hi⟩)

theorem projDim_insert (hi : i ∈ used a W) (G : LabelSet) :
    projDim a W (insert i G) = 1 + projDim a (cutRow a W i) G := by
  rw [← Finset.singleton_union,Finset.union_comm,projDim_union,projDim_single hi,ker_single]
  rfl

theorem pick_rows (a : Factors F) (W : Space F) (D : LabelSet) {n : ℕ}
    (hd : finrank F W ≤ n) : ∃ G ⊆ D, G.card ≤ n ∧ W ⊓ (evaluate a G).ker ≤ (evaluate a D).ker := by
  induction n generalizing W with
  | zero =>
    have he : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    exact ⟨∅,Finset.empty_subset _,le_rfl,inf_le_left.trans (he.le.trans bot_le)⟩
  | succ n ih =>
    by_cases hn : (used a W ∩ D).Nonempty
    · obtain ⟨i,hi⟩ := hn
      obtain ⟨ha,hI⟩ := Finset.mem_inter.mp hi
      have := cutRow_dim ha
      obtain ⟨G,hG,hc,hk⟩ := ih (cutRow a W i) (by omega)
      refine ⟨insert i G,Finset.insert_subset hI hG,
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hc _),?_⟩
      rw [← Finset.singleton_union,ker_union,ker_single,← inf_assoc]
      exact hk
    refine ⟨∅,Finset.empty_subset _,Nat.zero_le _,fun w hw => mem_evaluate_ker.mpr ?_⟩
    exact fun i hi => notMem_supp.mp fun hv =>
      hn ⟨i,Finset.mem_inter.mpr ⟨supp_subset hw.1 hv,hi⟩⟩

theorem removable_group (hd : projDim a P D = 4) (hp : finrank F P = 4)
    (hs : D ⊆ used b Y) (hn : 8 < D.card)
    (hh : ∀ i ∈ D, (D ∩ group b Y i).card ≤ 2) :
    ∃ i ∈ D, projDim a P (D \ group b Y i) = 4 := by
  obtain ⟨G,hg,hc,hk⟩ := pick_rows a P D hp.le
  let H := G.biUnion (fun i => D ∩ group b Y i)
  have hH : H.card ≤ 8 := by
    refine Finset.card_biUnion_le.trans ?_
    have hm := Finset.sum_le_sum (s := G) (fun i hi => hh i (hg hi))
    rw [Finset.sum_const,smul_eq_mul] at hm
    omega
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp
    (show ¬ D ⊆ H from fun h => hn.not_ge ((Finset.card_le_card h).trans hH))
  have hl : G ⊆ D \ group b Y i := by
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨hg hj,fun he => ?_⟩
    apply hi'
    apply Finset.mem_biUnion.mpr
    exact ⟨j,hj,Finset.mem_inter.mpr ⟨hi,mem_group.mpr ⟨hs hi,(mem_group.mp he).2.symm⟩⟩⟩
  exact ⟨i,hi,le_antisymm ((projDim_le_dim _ _ _).trans hp.le)
    ((hd.ge.trans (projDim_of_cut_eq hk)).trans (projDim_sub _ _ hl))⟩

end
end OctonionRank.RankTwenty
