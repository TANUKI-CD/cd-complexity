module

public import OctonionRank.RankTwenty.MatchPlane

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


theorem inter_supp_eq {U : Space F} (hv : v ∈ U) (he : used c U ∩ I = G) :
    supp c v ∩ I = G ∩ supp c v := by
  ext i
  rw [← he,Finset.mem_inter,Finset.mem_inter,Finset.mem_inter]
  exact ⟨fun h => ⟨⟨supp_subset hv h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

namespace SilentFour
variable [Infinite F] {U : Space F}
variable (r : SilentFour a b c x I)
include r

theorem H_used (hu : U ≤ nextKernel x) (he : used c U ∩ I = G) :
    projDim a (prevKernel x) G + projDim b (tangent x) G ≤ G.card := by
  obtain ⟨v,hv,hs⟩ := generic_input c U
  exact r.H_point (hu hv) (by rw [hs,he])

/-- A projective line of first rows contributes at least three
relations on the tangent rows once the support is too large for
two individual groups. This avoids a choice of binary coordinates. -/
theorem H_three (hu : U ≤ nextKernel x) (m : MatchPlane a c (prevKernel x) U I G)
    {n : ℕ} (hs : ∀ J ⊆ G, projDim a (prevKernel x) J ≤ 1 → J.card ≤ n)
    (hlarge : n + n < G.card) : projDim b (tangent x) G + 3 ≤ G.card := by
  have hd : finrank F U = 2 := by
    have hh := hs _ (Finset.Subset.refl _)
    have := m.dim
    have := m.small
    by_contra hn
    have := hh (by omega)
    omega
  obtain ⟨v,hv,_,hn,h₁⟩ := m.drop hd (Finset.card_pos.mp (by omega))
  have hp := hs _ Finset.sdiff_subset h₁
  have hh := Finset.card_sdiff_add_card_inter G (supp c v)
  have h₂ : 2 ≤ projDim a (prevKernel x) (G ∩ supp c v) := by
    by_contra! hlt
    have := hs (G ∩ supp c v) Finset.inter_subset_left (by omega)
    omega
  have hj := r.H_point (hu hv) (inter_supp_eq hv m.live)
  have hk := r.H_increment hu m.live (G ∩ supp c v)
  rw [Finset.union_eq_left.mpr Finset.inter_subset_left,
    show G \ (G ∩ supp c v) = G \ supp c v by ext; simp] at hk
  have := projDim_pos_of_active ((Finset.sdiff_subset.trans m.sub).trans r.active.ge) hn
  omega

theorem H_step (h2 : (2 : F) ≠ 0) (h₁ : I.card = 13)
    (hu : U ≤ nextKernel x) (he : used c U ∩ I = G)
    (hs : projDim a (prevKernel x) (G \ H) ≤ 1) :
    projDim b (tangent x) (G ∪ H) ≤ projDim b (tangent x) H + 1 := by
  have hl : G ⊆ I := he.ge.trans Finset.inter_subset_right
  have := r.H_increment hu he H
  have := r.law.four_group_bound h2 (prev_singular r.base.1) (prev_dim r.base)
    r.active (Finset.sdiff_subset.trans hl) hs
  by_cases hn : (G \ H).Nonempty
  · have := projDim_pos_of_active ((Finset.sdiff_subset.trans hl).trans r.active.ge) hn
    omega
  have : (G \ H).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
  omega

theorem H_plane (h2 : (2 : F) ≠ 0) (h₁ : I.card = 13)
    (hu : U ≤ nextKernel x) (m : MatchPlane a c (prevKernel x) U I G) :
    projDim b (tangent x) G ≤ projDim a (prevKernel x) G := by
  have hcount := r.H_used hu m.live
  have hs : ∀ J ⊆ G, projDim a (prevKernel x) J ≤ 1 → J.card ≤ 2 := by
    intro J hj hr
    have := r.law.four_group_bound h2 (prev_singular r.base.1) (prev_dim r.base)
      r.active (hj.trans m.sub) hr
    omega
  by_cases he : G.Nonempty
  · have := projDim_pos_of_active (m.sub.trans r.active.ge) he
    have := m.small
    have := r.law.four_line_bound (prev_dim r.base) r.active m.sub m.small
    by_cases ht : 4 < G.card
    · have := r.H_three hu m hs ht
      by_contra hn
      have := hs _ (Finset.Subset.refl _) (by omega)
      omega
    by_cases hr : projDim a (prevKernel x) G ≤ 1
    · have := hs _ (Finset.Subset.refl _) hr
      omega
    omega
  have := Finset.not_nonempty_iff_eq_empty.mp he
  rw [this,Finset.card_empty] at hcount
  rw [this]
  omega

end SilentFour

end
end OctonionRank.RankTwenty
