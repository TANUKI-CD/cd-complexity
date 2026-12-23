module

public import OctonionRank.RankTwenty.FourCut

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


theorem C_line_small (hg : G ⊆ s) (hr : projDim a W G ≤ 2) :
    finrank F (shortened c (nextKernel x) s G) ≤ 2 := by
  by_contra! hh
  have hv := (h.whole.law.rot.rot.cap3 h.two).mono ((next_singular h.whole.base.1).restrict
    (short_le _ _ _ _)) (show 3 ≤ finrank F (shortened c (nextKernel x) s G) from hh)
  have := hv.trans ((Finset.card_le_card (h.C_used G)).trans (Finset.card_union_le _ _))
  have := h.line hg hr
  have := h.holes
  omega

theorem C_group_small (hi : i ∈ used a W) :
    finrank F (liftC a c W x s i) ≤ 1 := by
  by_contra! hh
  have hv := h.whole.law.rot.rot.weight_two (W := liftC a c W x s i) hh
  have := hv.trans ((Finset.card_le_card (h.C_used (group a W i))).trans (Finset.card_union_le _ _))
  have hm := h.whole.law.group_capacity h.flag.dim hi
  rw [h.active] at hm
  have := h.holes
  omega

theorem C_after_group (hi : i ∈ used a W) : 7 ≤ localRank c (s \ group a W i) := by
  let G := group a W i
  have hp := pencil_at_group h.flag.sing h.flag.dim hi
  have hx : x ∈ commonN (W ⊓ (evaluate a G).ker) :=
    mem_N_iff.mpr (inf_le_left.trans h.flag.left)
  have hl : (evaluate c (s \ G)).ker ≤ liftC a c W x s i :=
    fun _ hv => ⟨mem_next.mpr (hp.incident hx (mem_P.mpr fun _ hw =>
      ker_of_supportC h.whole.law h.active.le hw hv)),hv⟩
  have hu := (Submodule.finrank_mono hl).trans (h.C_group_small hi)
  have := localRank_add8 c (s \ G)
  change 7 ≤ localRank c (s \ G)
  omega

theorem after_group (hi : i ∈ used a W) :
    6 ≤ localRank b (s \ group a W i) ∧
    localRank b (s \ group a W i) + (group a W i).card + 3 ≤ s.card ∧
    localRank c (s \ group a W i) + (group a W i).card + 2 ≤ s.card := by
  have hp := pencil_at_group h.flag.sing h.flag.dim hi
  have hb := (h.whole.law.pencil_ranks hp).1
  have hh := h.whole.law.generic_ranks hp.sing hp.ne
  rw [used_group_cut hi,h.active] at hb hh
  have := h.C_after_group hi
  have := Finset.card_sdiff_add_card_eq_card ((group_sub a W i).trans h.active.le)
  omega

theorem group_bound (hi : i ∈ used a W) : (group a W i).card + 9 ≤ s.card := by
  have := h.after_group hi
  omega

theorem B_at_max (hi : i ∈ used a W) (hh : s.card ≤ (group a W i).card + 9) :
    SupportedB a b W z s i :=
  h.group_supported hi (by have := h.after_group hi; omega)

theorem C_at_max (hi : i ∈ used a W) (hh : s.card ≤ (group a W i).card + 9) :
    ∃ v ∈ liftC a c W x s i, v ≠ 0 := by
  let G := group a W i
  have hp := pencil_at_group h.flag.sing h.flag.dim hi
  have hx : x ∈ commonN (W ⊓ (evaluate a G).ker) :=
    mem_N_iff.mpr (inf_le_left.trans h.flag.left)
  have hh' := h.after_group hi
  have hr := localRank_add8 c (s \ group a W i)
  obtain ⟨v,hv,hn⟩ := exists_nonzero_of_dim (W := (evaluate c (s \ group a W i)).ker) (by omega)
  exact ⟨v,⟨mem_next.mpr (hp.incident hx (mem_P.mpr fun _ hw =>
    ker_of_supportC h.whole.law h.active.le hw hv)),hv⟩,hn⟩

theorem shared (hi : i ∈ used a W) (hv : v ∈ liftC a c W x s i) (hn : v ≠ 0) :
    (group a W i).card + 9 = s.card ∧ (supp c v).card = 6 ∧
      supp c v = (I \ s) ∪ group a W i ∧ SupportedB a b W z s i := by
  have hs := h.C_supp hv
  have := h.four.C_six hv.1 hn
  have := Finset.card_le_card hs
  have := Finset.card_union_le (I \ s) (group a W i)
  have := h.group_bound hi
  have := h.holes
  exact ⟨by omega,by omega,Finset.eq_of_subset_of_card_le hs (by omega),h.B_at_max hi (by omega)⟩

end FourCut

end
end OctonionRank.RankTwenty
