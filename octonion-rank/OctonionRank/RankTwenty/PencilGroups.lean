module

public import OctonionRank.RankTwenty.PencilRanks

@[expose] public section

/-! Roots of a pencil and the corresponding partition of its labels. -/
namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P : Space F}
  {G H s : Finset Labels} {i j : Labels} {x : Vec 8 F}

abbrev LabelSet := Finset Labels

def groups (a : Factors F) (W : Space F) :=
  (used a W).image (group a W)

theorem mem_groups : G ∈ groups a W ↔ ∃ i ∈ used a W, group a W i = G := Finset.mem_image

theorem groups_sub (h : G ∈ groups a W) : G ⊆ used a W := by
  obtain ⟨_,_,rfl⟩ := mem_groups.mp h
  apply group_sub

theorem groups_nonempty (h : G ∈ groups a W) : G.Nonempty := by
  obtain ⟨i,hi,rfl⟩ := mem_groups.mp h
  exact ⟨i,group_self hi⟩

theorem groups_contains (hi : i ∈ used a W) : ∃ G ∈ groups a W, i ∈ G :=
  ⟨_,mem_groups.mpr ⟨i,hi,rfl⟩,group_self hi⟩

theorem groups_disjoint (hg : G ∈ groups a W) (hh : H ∈ groups a W)
    (hne : G ≠ H) : Disjoint G H := by
  obtain ⟨i,_,rfl⟩ := mem_groups.mp hg
  obtain ⟨j,_,rfl⟩ := mem_groups.mp hh
  exact (group_dichotomy a W i j).resolve_left hne

theorem groups_pw (a : Factors F) (W : Space F) :
    (↑(groups a W) : Set LabelSet).PairwiseDisjoint (fun G => G) :=
  fun _ hg _ hh hn => groups_disjoint hg hh hn

theorem groups_union (a : Factors F) (W : Space F) :
    (groups a W).biUnion (fun G => G) = used a W := by
  ext i
  rw [Finset.mem_biUnion]
  exact ⟨by rintro ⟨_,hg,hi⟩; exact groups_sub hg hi,groups_contains⟩

theorem groups_card (a : Factors F) (W : Space F) :
    ∑ G ∈ groups a W, G.card = (used a W).card :=
  (Finset.card_biUnion (groups_pw a W)).symm.trans (congrArg Finset.card (groups_union a W))

theorem ker_cut_root (hw : Pencil W) (hi : i ∈ used a W) (hx : x ∈ W)
    (hn : x ≠ 0) (hz : a i x = 0) :
    W ⊓ (a i).ker = Submodule.span F {x} := by
  obtain ⟨u,hu,hau⟩ := mem_used.mp hi
  have hd := cut_dim W hu hau
  rw [hw.dim] at hd
  exact (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show x ∈ W ⊓ (a i).ker from ⟨hx,hz⟩))
    (by rw [finrank_span_singleton hn]; omega)).symm

theorem Pencil.group_root (hw : Pencil W) (hg : G ∈ groups a W) :
    ∃ x ∈ W, Point x ∧ supp a x = used a W \ G := by
  obtain ⟨i,hi,rfl⟩ := mem_groups.mp hg
  obtain ⟨x,hx,hp,hs⟩ := hw.root a i
  have hz : a i x = 0 := notMem_supp.mp fun ht => Finset.notMem_erase _ _ (hs ht)
  refine ⟨x,hx,hp,Finset.Subset.antisymm ?_ ?_⟩
  · intro j hj
    exact Finset.mem_sdiff.mpr ⟨supp_subset hx hj,fun hm => mem_supp.mp hj (group_kill hx hz hm)⟩
  · intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
    apply mem_supp.mpr
    intro he
    exact h₂ (mem_group.mpr ⟨h₁,(ker_cut_root hw h₁ hx hp.1 he).trans
      (ker_cut_root hw hi hx hp.1 hz).symm⟩)

theorem Pencil.group_bound (hw : Pencil W) {m : ℕ} (ha : Lower a m) (hg : G ∈ groups a W) :
    G.card + m ≤ (used a W).card := by
  obtain ⟨x,_,hx,he⟩ := hw.group_root hg
  have hh := ha x hx
  rw [he] at hh
  have := Finset.card_sdiff_add_card_eq_card (groups_sub hg)
  omega

theorem Pencil.one_direction (hw : Pencil W) (hg : G ∈ groups a W) :
    finrank F (W.map (evaluate a G)) = 1 := by
  obtain ⟨x,hx,hp,he⟩ := hw.group_root hg
  have h : x ∈ (evaluate a G).ker := by
    rw [← supp_disjoint,he]
    exact Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp hi).2
  obtain ⟨i,hi⟩ := groups_nonempty hg
  obtain ⟨v,hv,hav⟩ := mem_used.mp (groups_sub hg hi)
  have hn : W.map (evaluate a G) ≠ ⊥ := by
    intro hzero
    have he' : evaluate a G v ∈ W.map (evaluate a G) := Submodule.mem_map_of_mem hv
    rw [hzero,Submodule.mem_bot] at he'
    exact hav (evaluate_zero.mp he' i hi)
  have h₁ := dim_map_inf (evaluate a G) W
  rw [hw.dim] at h₁
  have h₂ : finrank F ↥(W ⊓ (evaluate a G).ker) ≠ 0 :=
    fun hzero => hp.1 (Submodule.mem_bot F |>.mp ((Submodule.finrank_eq_zero.mp hzero).le ⟨hx,h⟩))
  have h₃ := mt Submodule.finrank_eq_zero.mp hn
  omega

theorem Pencil.in_group (hw : Pencil W) (hs : s ⊆ used a W)
    (hne : s.Nonempty) (hr : finrank F (W.map (evaluate a s)) ≤ 1) :
    ∃ G ∈ groups a W, s ⊆ G := by
  have h₁ := dim_map_inf (evaluate a s) W
  rw [hw.dim] at h₁
  obtain ⟨x,hx,hx'⟩ := exists_nonzero_of_dim (W := W ⊓ (evaluate a s).ker) (by omega)
  obtain ⟨i,hi⟩ := hne
  have he (j : Labels) (hj : j ∈ s) :=
    ker_cut_root hw (hs hj) hx.1 hx' (mem_evaluate_ker.mp hx.2 j hj)
  exact ⟨_,mem_groups.mpr ⟨i,hs hi,rfl⟩,fun j hj =>
    mem_group.mpr ⟨hs hj,(he j hj).trans (he i hi).symm⟩⟩

theorem Law.group_ker (h : Law a b c) (hw : Pencil W) (hg : G ∈ groups a W) :
    ∃ x ∈ W, Point x ∧
      (evaluate b (used a W \ G)).ker ≤ nextKernel x ∧
      (evaluate c (used a W \ G)).ker ≤ prevKernel x := by
  obtain ⟨x,hx,hp,he⟩ := hw.group_root hg
  rw [← he]
  exact ⟨x,hx,hp,fun _ hy => h.kerB hy,fun _ hz => h.kerC hz⟩

theorem Law.group_fans (h : Law a b c) (hw : Pencil W) (hg : G ∈ groups a W) :
    (evaluate b (used a W \ G)).ker ≤ fanN W ∧
    (evaluate c (used a W \ G)).ker ≤ fanP W := by
  obtain ⟨x,hx,hp,hb,hc⟩ := h.group_ker hw hg
  exact ⟨hb.trans (next_le_fan hx hp.1),hc.trans (prev_le_fan hx hp.1)⟩

end
end OctonionRank.RankTwenty
