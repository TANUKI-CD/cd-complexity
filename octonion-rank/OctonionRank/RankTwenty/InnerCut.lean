module

public import OctonionRank.RankTwenty.FiveSetup

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


/-- An arbitrary three-dimensional section of the four-space at x.
The label set s is its exact support. -/
structure InnerCut (a b c : Factors F) (x z : Vec 8 F) (I s : LabelSet)
    (W : Space F) : Prop where
  whole : SilentFour a b c x I
  two : (2 : F) ≠ 0
  flag : NullFlag W x z
  active : used a W = s

namespace InnerCut
variable (h : InnerCut a b c x z I s W)
include h


theorem sub : s ⊆ I :=
  h.active.ge.trans ((used_mono h.flag.left).trans h.whole.active.le)

theorem silent : x ∈ (evaluate b s).ker := ker_mono b h.sub h.whole.silent

theorem rankB : localRank b s = 7 := (h.flag.rankB h.whole.law h.active.le).2.mpr h.silent

theorem Bdim : projDim b (prevKernel z) s = 3 := by
  have := h.flag.localB h.whole.law h.active.le
  rw [h.rankB] at this
  omega

theorem group_supported (hi : i ∈ used a W) (he : localRank b (s \ group a W i) = 6) :
    SupportedB a b W z s i := by
  let G := group a W i
  have hp := pencil_at_group h.flag.sing h.flag.dim hi
  have hz : z ∈ commonP (W ⊓ (evaluate a G).ker) :=
    mem_P_iff.mpr (inf_le_left.trans h.flag.right)
  have hl : (evaluate b (s \ G)).ker ≤ prevKernel z :=
    fun _ hv => mem_prev.mpr (hp.incident (mem_N.mpr fun _ hw =>
      ker_of_support h.whole.law h.active.le hw hv) hz)
  have hh := localRank_add8 b (s \ G)
  refine ⟨hi,⟨(prev_singular h.flag.last.1).restrict (short_le _ _ _ _),?_⟩⟩
  change finrank F ↥(prevKernel z ⊓ (evaluate b (s \ G)).ker) = 2
  rw [inf_eq_right.mpr hl]
  change localRank b (s \ G) = 6 at he
  omega

theorem group_at_eight [Infinite F] (hi : i ∈ used a W)
    (hg : (group a W i).card + 8 = s.card) : SupportedB a b W z s i := by
  apply h.group_supported hi
  have hp := pencil_at_group h.flag.sing h.flag.dim hi
  have hr := h.whole.law.pencil_ranks hp
  have hh := h.whole.law.generic_ranks hp.sing hp.ne
  rw [used_group_cut hi,h.active] at hr hh
  have := Finset.card_sdiff_add_card_eq_card ((group_sub a W i).trans h.active.le)
  omega

theorem B_support (hi : i ∈ used a W) (hg : 1 ≤ projDim b (liftB a b W z s i) s) :
    SupportedB a b W z s i := by
  refine ⟨hi,⟨(prev_singular h.flag.last.1).restrict (short_le _ _ _ _),?_⟩⟩
  have hh := h.flag.B_short_upper h.whole.law h.active.le (group a W i)
  rw [group_one_rank hi] at hh
  have hr := short_rank (h.flag.fourB h.whole.law h.active.le) (group a W i)
  have := dim_pos_mem h.silent h.flag.first.1
  unfold liftB at hg ⊢
  unfold projDim at hg
  omega

theorem B_basis [Infinite F] (ht : 3 ≤ matchDim a b W (prevKernel z) s) :
    ∃ l r, BThree a b W z s l r := by
  obtain ⟨p⟩ : Nonempty (PivotsOn a b W (prevKernel z) s 3) := by
    rw [← h.active] at ht ⊢
    exact pick_on ht
  have hh := (p.triple_dim h.active.symm h.Bdim 0 1 2 (by decide) (by decide) (by decide)).trans
    (h.flag.B_short_rank h.whole.law h.active.le h.silent _)
  let l := fun i => (p.p i : Labels)
  obtain ⟨r,hr⟩ := label_basis a W l h.flag.dim (by
    intro u hu he
    apply joint_zero (le_antisymm (projDim_le_dim _ _ _) (h.flag.dim.le.trans hh)) hu
    intro j hj
    simp only [Finset.mem_union] at hj
    rcases hj with (hj|hj)|hj <;> exact group_kill hu (he _) hj)
  refine ⟨l,r,hr,fun i => h.B_support (hr.active i) ?_⟩
  have hh := p.groups_dim h.active.symm h.Bdim (group a W (p.p i)) {i}
    (fun j hj => by rw [Finset.mem_singleton.mp hj])
  rwa [Finset.card_singleton] at hh

end InnerCut

end
end OctonionRank.RankTwenty
