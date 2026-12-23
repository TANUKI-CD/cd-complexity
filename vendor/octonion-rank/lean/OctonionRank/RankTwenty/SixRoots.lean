module

public import OctonionRank.RankTwenty.SharedPencil

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


/-- Three distinct points of weight six on the same pencil. -/
structure RootsSix (a : Factors F) (W : Space F) (u v : Vec 8 F) : Prop where
  left : u ∈ W
  right : v ∈ W
  first : u ≠ 0
  second : v ∉ Submodule.span F {u}
  one : (supp a u).card = 6
  two : (supp a v).card = 6
  three : (supp a (u+v)).card = 6

theorem RootsSix.ne_second (h : RootsSix a W u v) : v ≠ 0 :=
  fun he => h.second (he.symm ▸ (Submodule.span F {u}).zero_mem)

theorem RootsSix.ne_sum (h : RootsSix a W u v) : u + v ≠ 0 := by
  intro he
  have := h.three
  rw [he,supp_zero,Finset.card_empty] at this
  omega

theorem pencil_six (hm : Lower a 6) (hp : Pencil P) (hle : P ≤ W)
    (hc : (used a P).card ≤ 9)
    (hh : ∀ w ∈ P, w ≠ 0 → ∀ j ∈ used a P, a j w = 0 → (supp a w).card = 6) :
    ∃ u v, RootsSix a W u v := by
  have ht (w : Vec 8 F) (hw : w ∈ P) (hn : w ≠ 0) :
      ∃ j : used a P, a j w ≠ 0 := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6)
      (hm _ ⟨hn,hp.sing _ hw⟩))
    exact ⟨⟨j,supp_subset hw hj⟩,mem_supp.mp hj⟩
  obtain ⟨i,j,_,⟨u,hu,hu',huj⟩,⟨v,hv,hv',hvi⟩⟩ :=
    hp.dual_pair (a := a) (fun j : used a P => j.val) ht
  have hnu : u ≠ 0 := fun h => hu' (by rw [h,map_zero])
  have hnv : v ≠ 0 := fun h => hv' (by rw [h,map_zero])
  have h₁ := hh u hu hnu j j.property huj
  have h₂ := hh v hv hnv i i.property hvi
  have hboth := card_inter_ge (supp_subset (a := a) hu) (supp_subset hv)
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < (supp a u ∩ supp a v).card by omega)
  obtain ⟨hlu,hlv⟩ := Finset.mem_inter.mp hl
  let r := -a l u / a l v
  have hne : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mem_supp.mp hlu)) (mem_supp.mp hlv)
  have hr : r • v ∈ P := P.smul_mem r hv
  have hr' : a j (r • v) ≠ 0 := by rw [map_smul,smul_eq_mul]; exact mul_ne_zero hne hv'
  have hnr : r • v ∉ Submodule.span F {u} := by
    intro hm'
    obtain ⟨t,he⟩ := Submodule.mem_span_singleton.mp hm'
    exact hr' (by rw [← he,map_smul,huj,smul_zero])
  have hri : a i (r • v) = 0 := by rw [map_smul,hvi,smul_zero]
  refine ⟨u,r • v,hle hu,hle hr,hnu,hnr,h₁,hh _ hr (smul_ne_zero hne hnv) i i.property hri,?_⟩
  refine hh _ (P.add_mem hu hr) ?_ l (supp_subset hu hlu) ?_
  · intro h₀
    have hh' := congrArg (a i) h₀
    rw [map_add,hri,add_zero,map_zero] at hh'
    exact hu' hh'
  · rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ (mem_supp.mp hlv),
      add_neg_cancel]

theorem four_groups_roots (hm : Lower a 6) (hs : Singular W) (hd : finrank F W = 3)
    (hc : (used a W).card = 13) (hfour : (groups a W).card ≤ 4) :
    ∃ u v, RootsSix a W u v := by
  obtain ⟨i,hi,hb⟩ := four_groups_big hfour hc
  have hp := pencil_at_group hs hd hi
  rw [group_ker_eq hi] at hp
  apply pencil_six hm hp inf_le_left
  · rw [← group_ker_eq hi,used_group_cut hi]
    have := Finset.card_sdiff_add_card_eq_card (group_sub a W i)
    omega
  exact fun _ hw hn _ hj hz => weight_after_big hm hs hd hc hfour hi hb hw hn hj hz

namespace Shared
variable [Infinite F] (h : Shared a b c x z I W Y Z)
include h

theorem roots {d : I → F} (hd : d ∈ multiplierSpace a b W Y I) (hn : d ≠ 0) :
    ∃ u v, RootsSix a W u v := by
  obtain ⟨p⟩ := h.four_pivots hd hn
  have hz : projDim a (nextKernel z) I = 4 := by
    obtain ⟨t,g⟩ := h.cz
    have := g.Cdim
    have := h.rankA
    omega
  have ht := group_cover_small p h.second_full hz
    (h.cy.active.ge.trans (used_mono h.flag.right))
  have hsub : groups a W ⊆ groups b Y := by
    intro G hG
    obtain ⟨i,hi,rfl⟩ := mem_groups.mp hG
    have hj := h.cy.active.le hi
    exact mem_groups.mpr ⟨i,h.second_full.ge hj,
      (h.pair.fit_group h.second_full hd hn hj).symm⟩
  exact four_groups_roots h.pair.lowA h.flag.sing h.flag.dim
    (by rw [h.cy.active,h.first.card]) ((Finset.card_le_card hsub).trans ht)

end Shared

end
end OctonionRank.RankTwenty
