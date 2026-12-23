module

public import OctonionRank.RankTwenty.FourSeven

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

namespace Four
variable (h : Four a b c x I)
include h

variable [IsAlgClosed F]


theorem C_pencil (hl : W ≤ nextKernel x) (hd : 2 ≤ finrank F W) :
    11 ≤ (used c W).card := h.C_step (fun _ => h.A_seven) (fun _ => h.C_seven)
      (by decide) hl hd

theorem C_line (hg : G ⊆ I) (hr : projDim c (nextKernel x) G ≤ 2) : G.card ≤ 4 := by
  have := h.C_rank_two (n := 11) hg hr fun _ => h.C_pencil
  omega

theorem A_line (hg : G ⊆ I) (hr : projDim a (prevKernel x) G ≤ 2) : G.card ≤ 4 := by
  apply h.reverse.C_line hg
  rwa [← h.reverse.Cdef,conjugate_cut,h.Adef,conjugate_proj]

theorem C_plane (hg : G ⊆ I) (hr : projDim c (nextKernel x) G ≤ 3) : G.card ≤ 8 := by
  have hd := projDim_add c (nextKernel x) G
  rw [next_dim h.base] at hd
  obtain ⟨v,hv,hv'⟩ := exists_nonzero_of_dim (W := nextKernel x ⊓ (evaluate c G).ker) (by omega)
  have := h.C_seven hv.1 hv'
  have := disjoint_card (h.C_supp hv.1) hg (supp_disjoint.mpr hv.2)
  have := h.card
  omega

theorem A_plane (hg : G ⊆ I) (hr : projDim a (prevKernel x) G ≤ 3) : G.card ≤ 8 := by
  apply h.reverse.C_plane hg
  rwa [← h.reverse.Cdef,conjugate_cut,h.Adef,conjugate_proj]

theorem A_large (hg : G ⊆ I) (hc : 8 < G.card) : projDim a (prevKernel x) G = 4 := by
  have := projDim_le_dim a (prevKernel x) G
  have := prev_dim h.base
  have := h.A_plane hg
  omega

theorem C_large (hg : G ⊆ I) (hc : 8 < G.card) : projDim c (nextKernel x) G = 4 := by
  have := projDim_le_dim c (nextKernel x) G
  have := next_dim h.base
  have := h.C_plane hg
  omega

theorem A_pair (hg : G ⊆ I) (hr : projDim a (prevKernel x) G ≤ 1) : G.card ≤ 1 := by
  rcases G.eq_empty_or_nonempty with he|⟨i,hi⟩
  · simp [he]
  have hh := rank_one_in_group (hg.trans h.A_full.ge) hi hr
  rw [h.A_simple (hg hi)] at hh
  exact (Finset.card_le_card hh).trans (Finset.card_singleton _).le

theorem C_pair (hg : G ⊆ I) (hr : projDim c (nextKernel x) G ≤ 1) : G.card ≤ 1 := by
  apply h.reverse.A_pair hg
  rwa [← h.reverse.Adef,conjugate_cut,h.Cdef,conjugate_proj]

end Four

end
end OctonionRank.RankTwenty
