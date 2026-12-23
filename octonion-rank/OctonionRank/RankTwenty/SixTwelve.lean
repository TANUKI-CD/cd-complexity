module

public import OctonionRank.RankTwenty.TwelveNormal

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem twelve_pin (hn : s.card = 12) (ho : i ∉ s) (he : I = insert i s) :
    ∃ k, SupportedB a b W z s k ∧ Pinned a b c W Z z s k := by
  by_contra! ht
  have hh : ∀ k, SupportedB a b W z s k → a k (normal (a i)) = 0 :=
    fun k g => (h.normal_of_free ho he g (ht k g)).2.1
  obtain ⟨k,g⟩ : ∃ k, SupportedB a b W z s k := by
    by_contra! hb
    obtain ⟨w,hw,hnw⟩ := exists_nonzero_of_dim (W := W) (by rw [h.flag.dim]; decide)
    exact hnw (h.twelve_total hn hw fun j g => (hb j g).elim)
  obtain ⟨hw,_,hne⟩ := h.normal_of_free ho he g (ht k g)
  exact hne (h.twelve_total hn hw hh)

theorem no_twelve (hn : s.card = 12) : False := by
  obtain ⟨o,ho,he⟩ := has_omission h.sub (by rw [h.six.card,hn])
  obtain ⟨i,g,hp⟩ := h.twelve_pin hn ho he
  have ht : 3 ≤ matchDim a c W (nextKernel x) s := by
    have := h.twelve_C_full hn
    have := h.lower
    have := h.Bmax
    omega
  rw [← h.active] at ht
  obtain ⟨p⟩ := pick_on ht
  rw [h.active] at p
  have hk : ∃ k, projDim a W (lanes s (p.d k)) = 2 := by
    by_contra! hh
    exact h.force_singles p (fun k => by have := h.C_lane_small p k; have := hh k; omega) g hp
  obtain ⟨k,hk⟩ := hk
  have hr : ∀ j ∈ used a W, projDim c (nextKernel x) (group a W j) ≤ 1 :=
    fun _ hj => h.C_split_rank p hk hj
  have hz := ((h.pin_eq g hp (hr _ g.active)).ge g.center).1
  obtain ⟨l,gl,hl⟩ := h.twelve_free hn hz hr
  obtain ⟨hw,_,hne⟩ := h.normal_of_free ho he gl hl
  obtain ⟨j,gj,hj⟩ := h.twelve_visible hn ho he hz hne
  apply hne
  apply h.twelve_total hn hw
  intro r gr
  by_cases hb : Pinned a b c W Z z s r
  · exact h.normal_on_pin ho he gr hb gj hj hr
  exact (h.normal_of_free ho he gr hb).2.1

theorem full : s = I := by
  apply Finset.eq_of_subset_of_card_le h.sub
  have := h.six.card
  have := h.twelve
  by_contra! hn
  exact h.no_twelve (by omega)

end SixCut

theorem Six.full [Infinite F] (h : Six a b c x I) : used a (cutBy a I) = I := by
  obtain ⟨_,hh⟩ := h.cut
  exact hh.full

theorem Six.full_both [Infinite F] (h : Six a b c x I) :
    used a (cutBy a I) = I ∧ used c (cutBy c I) = I := by
  have hh := h.reverse.full
  rw [conj_used_cut] at hh
  exact ⟨h.full,hh⟩

end
end OctonionRank.RankTwenty
