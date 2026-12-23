module

public import OctonionRank.RankTwenty.SixTranspose

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem Law.orth_subspaces (h : Law a b c) (hv : G ⊆ supp c v)
    (hz : ∀ w ∈ W, ∀ u ∈ P, cyc w u v = 0)
    (hs : ∀ w ∈ W, ∀ u ∈ P, ∀ i ∈ supp c v, a i w ≠ 0 → b i u ≠ 0 → i ∈ G) :
    projDim a W G + projDim b P G ≤ G.card := by
  have hn : ∀ i, weights c v G i ≠ 0 := fun i => mem_supp.mp (hv i.property)
  rw [← Fintype.card_coe G]
  apply weighted_bound hn
  rintro _ ⟨w,hw,rfl⟩ _ ⟨u,hu,rfl⟩
  rw [← h.rot.rot.trim v w u G,cyc_rot,hz _ hw _ hu]
  intro i hi
  by_contra! he
  exact hi (hs _ hw _ hu i (mem_supp.mpr he.1) he.2.1 he.2.2)

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem other_rank (f : NullFlag Z y x) (hy : y ∉ W) (g : OtherB c b Z x y s i) :
    2 ≤ projDim a W (group c Z i) := by
  have hp := pencil_at_group f.sing f.dim g.active
  rw [group_ker_eq g.active] at hp
  have hh : W ⊓ (evaluate a (group c Z i)).ker < commonN (Z ⊓ (c i).ker) := by
    refine lt_of_le_not_ge (fun _ hw => mem_N_iff.mpr (h.off_other f g hw.1 hw.2)) ?_
    exact fun he => hy (he (mem_N_iff.mpr (inf_le_left.trans f.left))).1
  have hl := Submodule.finrank_lt_finrank_of_lt hh
  rw [hp.next.dim] at hl
  have := projDim_add a W (group c Z i)
  have := h.flag.dim
  omega

theorem kills_disjoint (hz : z ∉ Z) (g : SupportedB a b W z s i)
    (hw : w ∈ W) (hv : v ∈ Z) (hn : v ≠ 0)
    (hd : Disjoint (supp a w) (supp c v)) : a i w = 0 := by
  by_contra he
  have hk := supp_disjoint.mp
    (Disjoint.mono_right (group_subset_supp hw (mem_supp.mpr he)) hd.symm)
  exact hn (regular_zero hz hv (center_of_plane h.flag (h.off_B g hv hk)
    hw he (h.six.law.rot.rot.disjoint hd.symm)))

theorem other_kills (f : NullFlag Z y x) (hy : y ∉ W) (g : OtherB c b Z x y s i)
    (hw : w ∈ W) (hv : v ∈ Z) (hn : w ≠ 0)
    (hd : Disjoint (supp a w) (supp c v)) : c i v = 0 := by
  by_contra he
  have hk := supp_disjoint.mp (Disjoint.mono_right (group_subset_supp hv (mem_supp.mpr he)) hd)
  have hl := h.off_other f g hw hk
  have hh := add_line_eq (show Z ⊓ (c i).ker ≤ Z from inf_le_left)
    (cut_dim Z hv he) hv (fun hh => he hh.2)
  apply hn
  apply regular_zero hy hw
  rw [← f.lineB,mem_N_iff]
  exact hh.ge.trans (sup_le hl ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (mem_prev.mpr (h.six.law.rot.rot.disjoint hd.symm))))

theorem other_group_input (hi : i ∈ used c Z) :
    ∃ v ∈ Z, supp c v = s \ group c Z i := by
  obtain ⟨v,hv,he⟩ := generic_input c (Z ⊓ (evaluate c (group c Z i)).ker)
  exact ⟨_,hv.1,by rwa [used_group_cut hi,h.Z_full] at he⟩

theorem other_weight (hi : i ∈ used c Z) (hG : G ⊆ s)
    (hd : Disjoint G (group c Z i)) :
    projDim a W G + projDim b (shortened b (tangent x) s (G ∪ group c Z i)) G ≤ G.card := by
  obtain ⟨v,hv,hs⟩ := h.other_group_input hi
  apply h.six.law.orth_subspaces (v := v)
  · rw [hs]
    exact fun _ hg => Finset.mem_sdiff.mpr ⟨hG hg,Finset.disjoint_left.mp hd hg⟩
  · exact fun _ hw _ hu => pair_vanish h.flag.first (h.flag.left hw) (h.right hv) hu.1
  intro w hw u hu j hj _ hb
  rw [hs,Finset.mem_sdiff] at hj
  exact (Finset.mem_union.mp (short_local hu
    (Finset.mem_inter.mpr ⟨mem_supp.mpr hb,hj.1⟩))).resolve_right hj.2

theorem other_silent {k : Labels} (hk : w ∈ W)
    (hs : supp a w ⊆ group c Z i ∪ group c Z j)
    (f : SupportedB a b W z s k) (hz : z ∉ Z) : a k w = 0 := by
  obtain ⟨v,hv,hv',hi,hj⟩ := pair_zero_first h.pair.dimZ c i j
  apply h.kills_disjoint hz f hk hv hv'
  apply Finset.disjoint_left.mpr
  intro l hl hl'
  apply mem_supp.mp hl'
  rcases Finset.mem_union.mp (hs hl) with h₁|h₂
  · exact group_kill hv hi h₁
  exact group_kill hv hj h₂


end SixCut

end
end OctonionRank.RankTwenty
