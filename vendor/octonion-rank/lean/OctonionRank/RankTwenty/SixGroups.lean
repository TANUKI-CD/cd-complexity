module

public import OctonionRank.RankTwenty.TwelveSeven

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem used_group_cut (hi : i ∈ used a W) :
    used a (W ⊓ (evaluate a (group a W i)).ker) = used a W \ group a W i := by
  apply Finset.Subset.antisymm (used_inf_ker a _ W)
  intro j hj
  obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
  rw [group_ker_eq hi]
  by_contra hm
  exact hn (group_of_kernel hi hj fun w hw h₀ => by
    by_contra hne
    exact hm (mem_used.mpr ⟨w,⟨hw,h₀⟩,hne⟩))

theorem pencil_at_group (hw : Singular W) (hd : finrank F W = 3)
    (hi : i ∈ used a W) : Pencil (W ⊓ (evaluate a (group a W i)).ker) := by
  have hh := projDim_add a W (group a W i)
  rw [group_one_rank hi, hd] at hh
  exact ⟨hw.restrict inf_le_left, by omega⟩

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem C_group_small (hr : projDim a W G ≤ 1) :
    finrank F (shortened c (nextKernel x) s G) ≤ 1 := by
  have hh := h.pair.short_to h.right (next_dim h.flag.first) G
  rwa [h.pair.group hr, finrank_bot] at hh

theorem C_line_small (hr : projDim a W G ≤ 2) :
    finrank F (shortened c (nextKernel x) s G) ≤ 2 :=
  (h.pair.short_to h.right (next_dim h.flag.first) G).trans
    (Nat.add_le_add_right (h.pair.line hr) _)

theorem C_after_group (hi : i ∈ used a W) : 7 ≤ localRank c (s \ group a W i) := by
  let G := group a W i
  have hp := pencil_at_group h.flag.sing h.flag.dim hi
  have hx : x ∈ commonN (W ⊓ (evaluate a G).ker) :=
    mem_N_iff.mpr (inf_le_left.trans h.flag.left)
  have hl : (evaluate c (s \ G)).ker ≤ shortened c (nextKernel x) s G :=
    fun _ hv => ⟨mem_next.mpr (hp.incident hx (mem_P.mpr fun _ hw =>
      ker_of_supportC h.six.law h.active.le hw hv)),hv⟩
  have hu := (Submodule.finrank_mono hl).trans (h.C_group_small (group_one_rank hi).le)
  have := localRank_add8 c (s \ G)
  change 7 ≤ localRank c (s \ G)
  omega

theorem B_after_group (hi : i ∈ used a W) :
    6 ≤ localRank b (s \ group a W i) ∧
    localRank b (s \ group a W i) + (group a W i).card + 3 ≤ s.card := by
  have hp := pencil_at_group h.flag.sing h.flag.dim hi
  have hb := (h.six.law.pencil_ranks hp).1
  have hh := h.six.law.generic_ranks hp.sing hp.ne
  rw [used_group_cut hi,h.active] at hb hh
  have := h.C_after_group hi
  have := Finset.card_sdiff_add_card_eq_card ((group_sub a W i).trans h.active.le)
  omega

omit [Infinite F] in
theorem group_supported (hi : i ∈ used a W) (he : localRank b (s \ group a W i) = 6) :
    SupportedB a b W z s i := by
  let G := group a W i
  have hp := pencil_at_group h.flag.sing h.flag.dim hi
  have hz : z ∈ commonP (W ⊓ (evaluate a G).ker) :=
    mem_P_iff.mpr (inf_le_left.trans h.flag.right)
  have hl : (evaluate b (s \ G)).ker ≤ prevKernel z :=
    fun _ hv => mem_prev.mpr (hp.incident (mem_N.mpr fun _ hw =>
      ker_of_support h.six.law h.active.le hw hv) hz)
  have hh := localRank_add8 b (s \ G)
  refine ⟨hi,⟨(prev_singular h.flag.last.1).restrict (short_le _ _ _ _),?_⟩⟩
  change finrank F ↥(prevKernel z ⊓ (evaluate b (s \ G)).ker) = 2
  rw [inf_eq_right.mpr hl]
  change localRank b (s \ G) = 6 at he
  omega

theorem twelve_group (hn : s.card = 12) (hi : i ∈ used a W) :
    (group a W i).card ≤ 3 ∧ (3 ≤ (group a W i).card → SupportedB a b W z s i) := by
  have := h.B_after_group hi
  exact ⟨by omega,fun _ => h.group_supported hi (by omega)⟩

end SixCut

end
end OctonionRank.RankTwenty
