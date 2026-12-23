module

public import OctonionRank.RankTwenty.TenSupports

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


theorem Side.two_groups (h : Side a b W P) (hg : G ∈ live a b W P)
    (hh : H ∈ live a b W P) (hne : G ≠ H) :
    3 ≤ finrank F ↥((evaluate b (used a W \ G)).ker ⊔ (evaluate b (used a W \ H)).ker) := by
  have hd := groups_disjoint (mem_live.mp hg).1 (mem_live.mp hh).1 hne
  obtain ⟨v,hv,i,hi,hzi⟩ :=
    (h.block _ (mem_live.mp hg).1).lift_nonzero (mem_live.mp hg).2
  have hn : v ∉ (evaluate b (used a W \ H)).ker := fun hv' =>
    hzi (mem_evaluate_ker.mp hv' i (Finset.mem_sdiff.mpr ⟨groups_sub (mem_live.mp hg).1 hi,
      Finset.disjoint_left.mp hd hi⟩))
  have hl : (evaluate b (used a W \ H)).ker <
      (evaluate b (used a W \ G)).ker ⊔ (evaluate b (used a W \ H)).ker :=
    lt_of_le_of_ne le_sup_right (fun he => hn (he.ge (Submodule.mem_sup_left hv)))
  have ht := Submodule.finrank_lt_finrank_of_lt hl
  rw [(h.lifted_pencil hh).dim] at ht
  exact ht

/-- At most one double has its lifted pencil contained in a given
totally singular space. Two would produce a singular three-space
on at most thirteen labels. -/
theorem Side.exceptional (h : Side a b W P) (hb : Capacity b 3 14) (hw : (used a W).card = 10)
    (hy : Singular Y) : ∃ A : LabelSet, A.card ≤ 2 ∧ ∀ G ∈ live a b W P,
      G.card = 2 → (evaluate b (used a W \ G)).ker ≤ Y → G ⊆ A := by
  by_cases hx : ∃ G ∈ live a b W P, G.card = 2 ∧ (evaluate b (used a W \ G)).ker ≤ Y
  · obtain ⟨G,hg,h₂,hgY⟩ := hx
    refine ⟨G,h₂.le,?_⟩
    intro H hh h₂' hhY
    by_cases he : G = H
    · exact he.ge
    have hs := hb.mono (hy.restrict (sup_le hgY hhY)) (h.two_groups hg hh he)
    have hl : (evaluate b (used a W \ G)).ker ⊔ (evaluate b (used a W \ H)).ker ≤
        (evaluate b (used a W \ (G ∪ H))).ker := by
      apply sup_le <;> apply ker_mono
      · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
      · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_right
    have hr := hs.trans (Finset.card_le_card (used_mono hl))
    have ht := used_ker_bound b (used a W \ (G ∪ H))
    rw [show Fintype.card Labels = 19 from Fintype.card_fin _] at ht
    have := Finset.card_sdiff_add_card_eq_card (Finset.union_subset
      (groups_sub (mem_live.mp hg).1) (groups_sub (mem_live.mp hh).1))
    have := Finset.card_union_le G H
    omega
  exact ⟨∅, by simp, fun G hg h₂ hh => False.elim (hx ⟨G,hg,h₂,hh⟩)⟩

variable [Infinite F]

theorem Law.common_double (h : Law a b c) (hw : Pencil W) (ht : Tight a b c W)
    (hi : (used a W).card = 10) (ha : Lower a 8)
    (hu : OnTen b (fanN W) (used a W) u) (hv : OnTen c (fanP W) (used a W) v)
    {i : Labels} (hiu : i ∈ supp b u) (hiv : i ∈ supp c v) :
    ∃ G, i ∈ G ∧ G ∈ live a b W (fanN W) ∧ G ∈ live a c W (fanP W) ∧ G.card = 2 := by
  obtain ⟨G,hg,hgi⟩ := groups_contains (hu.sub hiu)
  have hb : 0 < projDim b (fanN W) G :=
    projDim_pos.mpr ⟨i,hgi,supp_subset hu.mem hiu⟩
  have hc : 0 < projDim c (fanP W) G :=
    projDim_pos.mpr ⟨i,hgi,supp_subset hv.mem hiv⟩
  have := (h.group_balance hw ht hg).2.2
  have := hw.group_bound ha hg
  exact ⟨G,hgi,mem_live.mpr ⟨hg,hb⟩,mem_live.mpr ⟨hg,hc⟩,by omega⟩

theorem Law.pencil_eleven (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7) :
    Capacity a 2 11 := by
  intro W hsing hd
  have hw : Pencil W := ⟨hsing,hd⟩
  have := h.pencil_ten h2 hm W hsing hd
  by_contra! hlt
  have hi : (used a W).card = 10 := by omega
  have ht := h.tight_ten h2 hm hw hi
  obtain ⟨hrb,hrc⟩ := h.ten_ranks h2 hm hw hi
  have hb := h.sideN h2 hm hw ht hrb
  have hc := h.sideP h2 hm hw ht hrc
  obtain ⟨y,hy,hyp⟩ := hb.kernel_point (hw.next.sing.restrict (h.commonN_ker _))
  obtain ⟨z,hz,hzp⟩ := hc.kernel_point (hw.prev.sing.restrict (h.commonP_ker _))
  have h0 := hw.incident (h.commonN_ker _ hy) (h.commonP_ker _ hz)
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h.on_ten h2 hm hw hi hb hc hy hyp hz hzp
  obtain ⟨B,hB,hB'⟩ := hb.exceptional (h.rot.seven_fourteen h2 hm.rot) hi (prev_singular hzp.1)
  obtain ⟨C,hC,hC'⟩ := hc.exceptional (h.rot.rot.seven_fourteen h2 hm.rot.rot) hi (next_singular hyp.1)
  have hsub : supp b u ∩ supp c v ⊆ B ∪ C := by
    intro i hit
    obtain ⟨hiu,hiv⟩ := Finset.mem_inter.mp hit
    obtain ⟨G,hgi,hgb,hgc,h₂⟩ := h.common_double hw ht hi (h.seven_eight h2 hm) hu hv hiu hiv
    by_contra hn
    have hnb : z ∉ commonN (evaluate b (used a W \ G)).ker := fun he =>
      hn (Finset.mem_union_left _ (hB' _ hgb h₂ (mem_N_iff.mp he) hgi))
    have hnc : y ∉ commonP (evaluate c (used a W \ G)).ker := fun he =>
      hn (Finset.mem_union_right _ (hC' _ hgc h₂ (mem_P_iff.mp he) hgi))
    have hG := (mem_live.mp hgb).1
    obtain ⟨x,_,hx,hx'⟩ := hw.group_root hG
    have hd' : (used a W \ G).card = 8 := by
      have := Finset.card_sdiff_add_card_eq_card (groups_sub hG)
      omega
    have hni : i ∉ used a W \ G := fun hs => (Finset.mem_sdiff.mp hs).2 hgi
    have h₁ := hu.full hiu Finset.sdiff_subset hni
    have h₂' := hv.full hiv Finset.sdiff_subset hni
    have := h.weight_eight h2 hm hx hx' hd' (ker_mono b Finset.sdiff_subset hy)
      hyp.1 (ker_mono c Finset.sdiff_subset hz) h0 hnc hnb
    omega
  have := Finset.card_le_card hsub
  have := Finset.card_union_le B C
  have := hu.six hv hi
  omega

theorem Law.seven_ten (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7) :
    Lower a 10 :=
  h.ten_of_eleven h2 hm (h.pencil_eleven h2 hm) (h.rot.pencil_eleven h2 hm.rot)
    (h.rot.rot.pencil_eleven h2 hm.rot.rot)

theorem no_eight (h2 : (2 : F) ≠ 0) : ¬ AtMinimum F 8 := by
  rintro ⟨a,b,c,h,hm,x,hx,hs⟩
  have := h.seven_ten h2 (hm.weaken (by decide)) x hx
  omega

theorem no_nine (h2 : (2 : F) ≠ 0) : ¬ AtMinimum F 9 := by
  rintro ⟨a,b,c,h,hm,x,hx,hs⟩
  have := h.seven_ten h2 (hm.weaken (by decide)) x hx
  omega

end
end OctonionRank.RankTwenty
