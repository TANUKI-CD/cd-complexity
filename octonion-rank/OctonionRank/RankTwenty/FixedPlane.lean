module

public import OctonionRank.RankTwenty.RowCompare

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

namespace Five
variable (h : Five a b c x I)
include h


variable [Infinite F]

theorem fixed_plane (hI : D ⊆ I) (hc : 8 < D.card)
    (ht : EveryMatch a b c x I D Y) (hy : finrank F Y = 3) :
    projDim a (prevKernel x) D ≤ 3 := by
  by_contra! hn
  have hD := le_antisymm ((projDim_le_dim a _ D).trans (prev_dim h.base).le)
    (show 4 ≤ projDim a (prevKernel x) D from hn)
  have hA := hI.trans h.active.ge
  obtain ⟨i,hi,hr⟩ := removable_group hD (prev_dim h.base) hA hc (by
    intro i hi
    apply h.no_triple (Finset.inter_subset_left.trans hI)
    exact (projDim_sub a _ Finset.inter_subset_right).trans (group_one_rank (hA hi)).le)
  obtain ⟨q,g⟩ := choose_general h.base a b
  obtain ⟨z,g',he,hp⟩ := g.exchange (hA hi)
  obtain ⟨d,hd,hs⟩ := ht q g
  obtain ⟨e,he',hs'⟩ := ht z g'
  have hf := restrict_cut_match hd (hI hi)
  have hf' : e ∈ multiplierSpace a c (cutRow a (sectionAt x q) i) (cutRow c Y i) I := by
    apply fits_choose
    intro w hw
    obtain ⟨v,hv,hfit⟩ := fit_exists he' (he.ge hw).2
    have hz : a i w = 0 := hw.2
    exact ⟨v,⟨hv,mem_ker.mpr (by rw [fits_iff.mp hfit i (hI hi),hz,mul_zero])⟩,hfit⟩
  have h₂ := cutRow_dim (match_active_at hd (hs.ge hi) (g.full.ge (hA hi)))
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (D \ group a (prevKernel x) i).card by
    have := projDim_le_card a (prevKernel x) (D \ group a (prevKernel x) i)
    omega)
  obtain ⟨hj,hjn⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨t,ht',hm⟩ := g.compare hi (hA hi) hD (by omega : finrank F (cutRow c Y i) = 2)
    hf hf' hA hs hs' hj (by rw [g.row_used (hA hi)]; exact Finset.mem_sdiff.mpr ⟨hA hj,hjn⟩)
  have hh := glue_match hd he' hp (Finset.sdiff_subset.trans hs.ge) ht' hm
  omega

omit [Infinite F] in
theorem plane_bound (hI : D ⊆ I) (hr : projDim a (prevKernel x) D ≤ 3) :
    D.card ≤ 10 := by
  have hd := projDim_add a (prevKernel x) D
  rw [prev_dim h.base] at hd
  obtain ⟨w,hw,hn⟩ := exists_nonzero_of_dim (W := prevKernel x ⊓ (evaluate a D).ker) (by omega)
  have := local_kill_bound h.law hn (h.H_labels hw.1) hw.2 hI h.card
  omega

theorem B_spans : projDim a (prevKernel x) (used c (nextKernel x) ∩ I) = 4 := by
  have hh := h.plane_bound (Finset.inter_subset_right (s₁ := used c (nextKernel x)) (s₂ := I))
  have := (projDim_le_dim a (prevKernel x) (used c (nextKernel x) ∩ I)).trans (prev_dim h.base).le
  have := h.Q_many
  by_contra hn
  have := hh (by omega)
  omega

end Five

end
end OctonionRank.RankTwenty
