module

public import OctonionRank.RankTwenty.SixFourth

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (hz : z ∉ Z) (f : NullFlag Z y x) (hf : BackCut a b c x y I s W Z)
  (m : PlaneB a b W z d w₀)
include hz f hf m


omit [Infinite F] in
theorem plane_subrank (hi : i ∈ used c Z) :
    2 ≤ projDim a W (lanes s d \ group c Z i) := by
  rw [← m.rank]
  apply projDim_of_cut_eq
  intro w hw
  obtain ⟨u,hu,hg⟩ := fit_exists m.mem hw.1
  apply hg.ker.mp
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr h.silent
  apply h.intrinsic_inter hz f hu
  apply BackCut.local_mem hf hi
  intro k hk
  by_contra hn
  have hh := Finset.mem_sdiff.mpr ⟨short_local (hg.short hu) hk,hn⟩
  apply mem_supp.mp (Finset.mem_inter.mp hk).1
  rw [fits_iff.mp hg k (Finset.mem_inter.mp hk).2,mem_evaluate_ker.mp hw.2 k hh,mul_zero]

theorem plane_four_away (hi : i ∈ used c Z) : 4 ≤ (lanes s d \ group c Z i).card := by
  let H := lanes s d \ group c Z i
  have ha : 2 ≤ projDim a W H := h.plane_subrank hz f hf m hi
  have hs : H ⊆ s := Finset.sdiff_subset.trans (lanes_sub _ _)
  have hh := h.other_weight hi hs (show Disjoint H (group c Z i) from Finset.sdiff_disjoint)
  have hl : shortened b (prevKernel z) s (lanes s d) ≤
      shortened b (tangent x) s (H ∪ group c Z i) := by
    intro u hu
    refine short_of_local ((prev_singular h.flag.last.1).tangent
      (mem_prev.mpr h.flag.product) hu.1) ((short_local hu).trans ?_)
    intro k hk
    by_cases hi' : k ∈ group c Z i
    · exact Finset.mem_union_right _ hi'
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hk,hi'⟩)
  have hb := (match_subrank m.mem (show H ⊆ lanes s d from Finset.sdiff_subset)).trans
    (projDim_mono _ hl _)
  change 4 ≤ H.card
  omega

theorem plane_not_four (hi : i ∈ used c Z) (hd : (group c Z i).card = 4)
    (hk : w₀ ∈ (evaluate a (group c Z i)).ker) : False := by
  have hh := h.zero_bound m.kill.1 m.ne (Finset.union_subset (lanes_sub s d)
    ((group_sub _ _ _).trans h.Z_full.le))
    (by rw [ker_union]; exact ⟨m.kill.2,hk⟩)
  have := h.plane_four_away hz f hf m hi
  rw [← Finset.sdiff_union_self_eq_union,Finset.card_union_of_disjoint Finset.sdiff_disjoint] at hh
  omega


end SixCut

end
end OctonionRank.RankTwenty
