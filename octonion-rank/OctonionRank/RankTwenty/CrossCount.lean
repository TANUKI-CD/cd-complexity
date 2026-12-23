module

public import OctonionRank.RankTwenty.Cross

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


namespace Cross
variable {Q : Space F} (h : Cross a b c Y Z P Q I)
include h

/-- In the absence of an omitted label, the lift outside Q must
overlap each opposite root in at least two places. -/
theorem full_group (he : used b Y = I) :
    ∃ G ∈ live b a Y P, G.card = 3 ∧ ∀ H ∈ groups c Z, 2 ≤ (G \ H).card := by
  obtain ⟨G,hg,v,hv,hn⟩ := h.outside
  refine ⟨G,hg,?_,?_⟩
  · have := h.side.pencil.group_bound h.low (mem_live.mp hg).1
    have := (congrArg Finset.card he).trans h.card
    by_contra hne
    obtain ⟨o,ho,ho',_⟩ := h.find_omission hg (by omega) hv hn
    exact ho' (he.ge ho)
  intro H hH
  obtain ⟨z,hz,hp,hs⟩ := h.other.group_root hH
  obtain ⟨i,hi,hai,hci⟩ := h.overlap hn hz hp.1
  have hsub : supp c z ⊆ Hᶜ := by
    rw [hs]
    exact fun _ hj => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
  have ht := h.two hg hv hz (he.ge hi) hai hci hsub
  rwa [← Finset.sdiff_eq_inter_compl] at ht

theorem outside_two (hr : Cross a c b Z Y Q P I) (he : used b Y = I)
    (hg : G ∈ live b a Y P) (h₃ : G.card = 3) (hh : H ∈ live c a Z Q)
    (hd : 2 ≤ (G \ H).card) : 2 ≤ (H \ G).card := by
  have h₁ := hr.size hh
  have h₂ := Finset.card_sdiff_add_card_inter G H
  have h₄ := Finset.card_sdiff_add_card_inter H G
  rw [Finset.inter_comm] at h₄
  by_cases hsmall : H.card = 2
  · have hs : H ⊆ used b Y := (groups_sub (mem_live.mp hh).1).trans (h.second.trans he.ge)
    obtain ⟨G',hG',hle⟩ := h.side.pencil.in_group hs
      (groups_nonempty (mem_live.mp hh).1) (hr.double _ hh hsmall)
    have hn : G' ≠ G := by
      rintro rfl
      rw [Finset.inter_eq_right.mpr hle] at h₂
      omega
    have hdis := (groups_disjoint hG' (mem_live.mp hg).1 hn).mono_left hle
    rwa [Finset.sdiff_eq_self_of_disjoint hdis]
  omega

theorem no_full (hr : Cross a c b Z Y Q P I) (he : used b Y = I) : False := by
  obtain ⟨G,hg,h₃,hd⟩ := h.full_group he
  let f : LabelSet → LabelSet := fun H => H \ G
  have hle : (live c a Z Q).biUnion f ⊆ I \ G := by
    intro i hi
    obtain ⟨H,hH,hj⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨hi',hn⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨h.second (groups_sub (mem_live.mp hH).1 hi'),hn⟩
  have hpw : (↑(live c a Z Q) : Set LabelSet).PairwiseDisjoint f := by
    intro H hH K hK hn
    exact (live_pw c a Z Q hH hK hn).mono Finset.sdiff_subset Finset.sdiff_subset
  have hh := Finset.card_le_card hle
  rw [Finset.card_biUnion hpw] at hh
  have hl := Finset.sum_le_sum (s := live c a Z Q) (fun H hH =>
    h.outside_two hr he hg h₃ hH (hd H (mem_live.mp hH).1))
  rw [Finset.sum_const,hr.side.count,smul_eq_mul] at hl
  have := Finset.card_sdiff_add_card_eq_card ((groups_sub (mem_live.mp hg).1).trans h.first)
  have := h.card
  unfold f at hh
  omega

theorem impossible (hr : Cross a c b Z Y Q P I) : False :=
  (h.one_full hr).elim (h.no_full hr) (hr.no_full h)

end Cross

end
end OctonionRank.RankTwenty
