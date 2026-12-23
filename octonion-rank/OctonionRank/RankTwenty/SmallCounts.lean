module

public import OctonionRank.RankTwenty.Capacities

@[expose] public section

/-! Finite group counts for the first short three-space obstructions. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F ι : Type*} [Field F] [DecidableEq ι] {A B C : Finset ι}

theorem union_three_le (A B C : Finset ι) :
    (A ∪ B ∪ C).card ≤ A.card + B.card + C.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

theorem union_three_pairs (A B C : Finset ι) :
    2 * (A ∪ B ∪ C).card ≤ (A ∪ B).card + (A ∪ C).card + (B ∪ C).card := by
  have h := Finset.card_union_add_card_inter (A ∪ C) (B ∪ C)
  rw [show (A ∪ C) ∪ (B ∪ C) = A ∪ B ∪ C by ext; simp; tauto] at h
  have hl : C ⊆ (A ∪ C) ∩ (B ∪ C) := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hx⟩
  have := Finset.card_le_card hl
  have := Finset.card_union_le (A ∪ B) C
  omega

theorem three_fives (G : Fin 3 → Finset ι)
    (h : ∀ i j, G i = G j ∨ Disjoint (G i) (G j))
    (hs : ∀ i, (G i).card ≤ 4)
    (hp : ∀ i j, i ≠ j → (G i ∪ G j).card = 5) : False := by
  have he (i j : Fin 3) (hne : i ≠ j) : (G i).card + (G j).card = 5 := by
    have hu := hp i j hne
    rcases h i j with hh|hd
    · rw [hh,Finset.union_idempotent] at hu
      have := hs j
      omega
    · rwa [Finset.card_union_of_disjoint hd] at hu
  have := he 0 1 (by decide)
  have := he 0 2 (by decide)
  have := he 1 2 (by decide)
  omega

theorem four_groups (G : Fin 4 → Finset ι)
    (h : ∀ i j, G i = G j ∨ Disjoint (G i) (G j))
    (hp : ∀ i j, (G i ∪ G j).card ≤ 5)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 7 ≤ (G i ∪ G j ∪ G k).card) : False := by
  have he (i j : Fin 4) (hne : i ≠ j) : (G i).card + (G j).card ≤ 5 := by
    have hg := hp i j
    rcases h i j with hh|hd
    · obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 4, i ≠ k ∧ j ≠ k := by
        by_cases hi : i = 0
        · by_cases hj : j = 1
          · exact ⟨2,by omega,by omega⟩
          exact ⟨1,by omega,hj⟩
        by_cases hj : j = 0
        · by_cases hl : i = 1
          · exact ⟨2,by omega,by omega⟩
          exact ⟨1,hl,by omega⟩
        exact ⟨0,hi,hj⟩
      have hu := ht i j k hne hik hjk
      rw [hh,Finset.union_idempotent] at hu
      have := hp j k
      omega
    · rwa [Finset.card_union_of_disjoint hd] at hg
  have hs (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      7 ≤ (G i).card + (G j).card + (G k).card :=
    (ht i j k hij hik hjk).trans (union_three_le _ _ _)
  have h01 := he 0 1 (by decide)
  have h02 := he 0 2 (by decide)
  have h03 := he 0 3 (by decide)
  have h12 := he 1 2 (by decide)
  have h13 := he 1 3 (by decide)
  have h23 := he 2 3 (by decide)
  have h012 := hs 0 1 2 (by decide) (by decide) (by decide)
  have h013 := hs 0 1 3 (by decide) (by decide) (by decide)
  have h023 := hs 0 2 3 (by decide) (by decide) (by decide)
  have h123 := hs 1 2 3 (by decide) (by decide) (by decide)
  by_cases h0 : (G 0).card ≤ 2
  · by_cases h1 : (G 1).card ≤ 2 <;> omega
  omega

variable {a b c : Factors F} {W P : Space F} {m : ℕ}

theorem no_four_pivots (hm : Lower a m) (hw : Singular W) (hd : finrank F W = 3)
    (hn : (used a W).card ≤ m + 5) (hp : finrank F (P.map (evaluate b (used a W))) = 4)
    (hh : ∀ G : Finset Labels,
      3 ≤ finrank F (shortened b P (used a W) G) → 7 ≤ G.card) :
    matchDim a b W P (used a W) ≤ 3 := by
  by_contra! ht
  obtain ⟨D⟩ := pick_on (show 4 ≤ matchDim a b W P (used a W) by omega)
  apply four_groups (fun i => group a W (D.p i))
    (fun _ _ => group_dichotomy _ _ _ _)
  · intro i j
    have := hm.group_pair hw hd (D.p i) (D.p j)
    omega
  · intro i j k hij hik hjk
    apply hh
    exact (D.triple_dim rfl hp i j k hij hik hjk).trans (Submodule.finrank_map_le _ _)

theorem no_three_pivots [Infinite F] {b' c' : Factors F} (h : Law a b' c') (hm : Lower a 7)
    (hw : Singular W) (hd : finrank F W = 3) (hn : (used a W).card = 12)
    (hp : finrank F (P.map (evaluate b (used a W))) = 3)
    (hh : ∀ G : Finset Labels,
      2 ≤ finrank F ((shortened b P (used a W) G).map (evaluate b (used a W))) → 5 ≤ G.card) :
    matchDim a b W P (used a W) ≤ 2 := by
  by_contra! ht
  obtain ⟨D⟩ := pick_on (show 3 ≤ matchDim a b W P (used a W) by omega)
  apply three_fives (fun i => group a W (D.p i))
    (fun _ _ => group_dichotomy _ _ _ _)
  · intro i
    have := h.group_capacity hd (D.p i).property
    omega
  · intro i j hij
    have := hm.group_pair hw hd (D.p i) (D.p j)
    have := hh _ (D.pair_dim rfl hp i j hij)
    omega

theorem eleven_no_split (hm : Lower a 7) (hb : Lower b 7) (hw : Singular W)
    (hd : finrank F W = 3) (hn : (used a W).card = 11)
    (hs : Singular P) (hdp : finrank F P = 4)
    (hp : finrank F (P.map (evaluate b (used a W))) = 3)
    (hle : (evaluate b (used a W)ᶜ).ker ≤ P)
    (hk : (used a W).card ≤ finrank F (evaluate b (used a W)ᶜ).ker + 10)
    (hk' : (evaluate b (used a W)).ker ≤ P) :
    matchDim a b W P (used a W) ≤ 2 := by
  by_contra! ht
  obtain ⟨D⟩ := pick_on (show 3 ≤ matchDim a b W P (used a W) by omega)
  let g (j : Fin 3) := group a W (D.p j)
  have hu : (g 0 ∪ g 1 ∪ g 2).card ≤ 6 := by
    have := union_three_pairs (g 0) (g 1) (g 2)
    have h01 : (g 0 ∪ g 1).card + 7 ≤ (used a W).card := hm.group_pair hw hd _ _
    have h02 : (g 0 ∪ g 2).card + 7 ≤ (used a W).card := hm.group_pair hw hd _ _
    have h12 : (g 1 ∪ g 2).card + 7 ≤ (used a W).card := hm.group_pair hw hd _ _
    omega
  have hl : 3 ≤ finrank F ((shortened b P (used a W) (g 0 ∪ g 1 ∪ g 2)).map
    (evaluate b (used a W))) :=
    D.triple_dim rfl hp 0 1 2 (by decide) (by decide) (by decide)
  have := dim_map_of_le _ hk'
  have := short_rank hk' (g 0 ∪ g 1 ∪ g 2)
  have := hb.short_intersection hs hle (g 0 ∪ g 1 ∪ g 2) (by omega)
  omega

end
end OctonionRank.RankTwenty
