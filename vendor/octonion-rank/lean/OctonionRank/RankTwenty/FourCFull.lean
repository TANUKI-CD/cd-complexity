module

public import OctonionRank.RankTwenty.FourLines

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}
namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


theorem row_budget (hs : s.card = 14) (hg : G ⊆ s)
    (hr : projDim a W G ≤ 2) : G.card ≤ 7 := by
  have hh := projDim_add a W G
  rw [h.flag.dim] at hh
  obtain ⟨w,hw,hn⟩ := exists_nonzero_of_dim (W := W ⊓ (evaluate a G).ker) (by omega)
  have := h.four.A_seven (h.flag.left hw.1) hn
  have := disjoint_card ((supp_subset hw.1).trans h.active.le) hg (supp_disjoint.mpr hw.2)
  omega

theorem C_full (hs : s.card = 14) (hd : δ ∈ multiplierSpace a c W (nextKernel x) s)
    (hn : δ ≠ 0) : projDim a W (lanes s δ) = 3 := by
  have hh := (projDim_le_dim a W (lanes s δ)).trans h.flag.dim.le
  by_contra he
  let G := lanes s δ
  let R := shortened c (nextKernel x) s G
  have hb : G.card ≤ 7 := h.row_budget hs (lanes_sub _ _) (by unfold G; omega)
  have hl : (used c R).card ≤ (I \ s).card + G.card :=
    (Finset.card_le_card (h.C_used G)).trans (Finset.card_union_le _ _)
  have := h.holes
  have hr : projDim a W G ≤ finrank F R := (match_short_rank hd).trans (projDim_le_dim _ _ _)
  have h₁ : projDim a W G ≤ 1 := by
    by_contra! h'
    have := h.four.C_pencil (show R ≤ nextKernel x from short_le _ _ _ _) (by omega)
    omega
  obtain ⟨i,hi⟩ := lanes_nonempty hn
  have ha := h.active.ge (lanes_sub _ _ hi)
  have hb' : G.card ≤ (group a W i).card :=
    Finset.card_le_card (rank_one_in_group ((lanes_sub _ _).trans h.active.ge) hi h₁)
  have h₂ := h.group_bound ha
  obtain ⟨w,hw,ha'⟩ := mem_used.mp ha
  obtain ⟨v,hv,hf⟩ := fit_exists hd hw
  obtain ⟨his,hdi⟩ := mem_lanes.mp hi
  have hn' : v ≠ 0 := fun hh => mul_ne_zero hdi ha'
    ((fits_iff.mp hf i his).symm.trans (by rw [hh,map_zero]))
  have := (h.four.C_seven hv hn').trans (Finset.card_le_card
    (supp_subset (show v ∈ R from hf.short hv)))
  omega

theorem C_few_zeros (hs : s.card = 14) (hd : δ ∈ multiplierSpace a c W (nextKernel x) s)
    (hn : δ ≠ 0) : (s \ lanes s δ).card ≤ 1 := by
  have hh := projDim_add c (nextKernel x) (s \ lanes s δ)
  rw [next_dim h.flag.first] at hh
  have hl := (match_short_rank hd).trans (projDim_le_dim _ _ _)
  rw [h.C_full hs hd hn] at hl
  unfold shortened at hl
  exact h.four.C_pair (Finset.sdiff_subset.trans h.sub) (by omega)

theorem C_only_zero (hs : s.card = 14) (hd : δ ∈ multiplierSpace a c W (nextKernel x) s)
    (hn : δ ≠ 0) {i j : s} (hi : δ i = 0) (hj : δ j = 0) : i = j := by
  apply Subtype.ext
  have ht : ∀ k : s, δ k = 0 → (k : Labels) ∈ s \ lanes s δ :=
    fun k hk => Finset.mem_sdiff.mpr ⟨k.property,fun he => lanes_mem.mp he hk⟩
  exact Finset.card_le_one.mp (h.C_few_zeros hs hd hn) _ (ht i hi) _ (ht j hj)

end FourCut

end
end OctonionRank.RankTwenty
