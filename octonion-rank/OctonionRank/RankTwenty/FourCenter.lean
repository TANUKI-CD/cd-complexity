module

public import OctonionRank.RankTwenty.FourBSingles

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


theorem C_apart (hi : i ∈ used a W) (hj : j ∈ used a W)
    (hv : v ∈ liftC a c W x s i) (hn : v ≠ 0)
    (hu : u ∈ liftC a c W x s j) (hn' : u ≠ 0)
    (he : group a W i ≠ group a W j) : s.card ≤ 12 := by
  have hh := h.line ((Finset.union_subset (group_sub _ _ i) (group_sub _ _ j)).trans h.active.le)
    ((projDim_union_le _ _ _ _).trans
      (Nat.add_le_add (group_one_rank hi).le (group_one_rank hj).le))
  rw [Finset.card_union_of_disjoint ((group_dichotomy _ _ _ _).resolve_left he)] at hh
  have := (h.shared hi hv hn).1
  have := (h.shared hj hu hn').1
  omega

theorem C_two (hs : 13 ≤ s.card) : matchDim a c W (nextKernel x) s ≤ 2 := by
  by_contra! hh
  obtain ⟨i,j,v,u,hv,hu,he⟩ := h.two_singles hh
  have := h.C_apart (h.active.ge hv.active) (h.active.ge hu.active) hv.mem hv.ne hu.mem hu.ne he
  omega

theorem center_rank (hi : i ∈ used a W) (hz : z ∈ liftC a c W x s i) :
    projDim b (prevKernel z) (supp c z) = 1 := by
  have hr := (h.whole.law.rot.rot.six_ranks h.two h.flag.last
    (h.shared hi hz h.flag.last.1).2.1).2
  have hl : (evaluate b (supp c z)).ker ≤ prevKernel z := h.whole.law.ker_suppC (Finset.Subset.refl _)
  have ht := projDim_add b (prevKernel z) (supp c z)
  rw [inf_eq_right.mpr hl,prev_dim h.flag.last] at ht
  have := localRank_add8 b (supp c z)
  omega

theorem center_silent (hi : i ∈ used a W) (hz : z ∈ liftC a c W x s i)
    (hu : u ∈ prevKernel z) (he : u ∈ (evaluate b (group a W i)).ker) :
    u ∈ (evaluate b (supp c z)).ker := by
  obtain ⟨_,_,hm,hs⟩ := h.shared hi hz h.flag.last.1
  obtain ⟨v,hv,j,hj,hn⟩ := h.B_witness hs
  have hg := short_local hv (Finset.mem_inter.mpr ⟨mem_supp.mpr hn,hj⟩)
  exact projDim_one_kill (hm.ge (Finset.mem_union_right _ hg))
    (mem_used.mpr ⟨_,hv.1,hn⟩) (h.center_rank hi hz).le hu (mem_evaluate_ker.mp he _ hg)

theorem center_alone (hi : i ∈ used a W) (hz : z ∈ liftC a c W x s i)
    (g : SupportedB a b W z s j) : group a W i = group a W j := by
  by_contra he
  obtain ⟨u,hu,hn⟩ := away_line g.pencil.dim.ge h.flag.first.1
  have hk := h.center_silent hi hz hu.1 (short_kernel ((group_sub _ _ _).trans h.active.le)
    ((group_dichotomy _ _ _ _).resolve_left he) hu)
  have ht := h.shared hi hz h.flag.last.1
  have hl : supp b u ∩ I ⊆ group a W j := by
    intro k hj
    obtain ⟨hk',hI⟩ := Finset.mem_inter.mp hj
    have hs : k ∈ s := by
      by_contra hh
      exact mem_supp.mp hk' (mem_evaluate_ker.mp hk k (ht.2.2.1.ge
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hI,hh⟩))))
    exact short_local hu (Finset.mem_inter.mpr ⟨hk',hs⟩)
  have := (h.B_four_labels hu.1 hn).trans (Finset.card_le_card hl)
  have := h.group_bound g.active
  have hs := h.line ((Finset.union_subset (group_sub _ _ i) (group_sub _ _ j)).trans h.active.le)
    ((projDim_union_le _ _ _ _).trans
      (Nat.add_le_add (group_one_rank hi).le (group_one_rank g.active).le))
  rw [Finset.card_union_of_disjoint ((group_dichotomy _ _ _ _).resolve_left he)] at hs
  have := ht.1
  omega

end FourCut

end
end OctonionRank.RankTwenty
