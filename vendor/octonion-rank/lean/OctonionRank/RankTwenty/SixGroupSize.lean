module

public import OctonionRank.RankTwenty.SixDimensions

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


theorem B_group_four (hi : i ∈ used a W) : (group a W i).card ≤ 4 := by
  have := h.B_after_group hi
  have := h.thirteen
  omega

theorem B_weight (hu : u ∈ tangent x) (he : supp b u ∩ s = G) :
    projDim c Z G + projDim a (prevKernel x) G ≤ G.card := by
  have hn : ∀ i, weights b u G i ≠ 0 :=
    fun i => mem_supp.mp ((Finset.mem_inter.mp (he.ge i.property)).1)
  rw [← Fintype.card_coe G]
  apply weighted_bound hn
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
  rw [← h.six.law.rot.trim u v w G,← cyc_rot w,pair_vanish h.flag.first hw (h.right hv) hu]
  intro i hi
  by_cases he' : b i u = 0
  · exact Or.inl he'
  right
  left
  by_contra hn'
  exact hi (he.le (Finset.mem_inter.mpr ⟨mem_supp.mpr he',
    h.Z_full.le (supp_subset hv (mem_supp.mpr hn'))⟩))

theorem B_local_kill (he : supp b u ∩ s ⊆ G) (hv : v ∈ Z)
    (hk : v ∈ (evaluate c G).ker) : zorn u v = 0 := by
  apply h.six.law.rot.disjoint
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact mem_supp.mp hj (mem_evaluate_ker.mp hk _ (he (Finset.mem_inter.mpr
    ⟨hi,h.Z_full.le (supp_subset hv hj)⟩)))

theorem B_local_rank (hz : z ∉ Z) (hu : u ∈ prevKernel z)
    (hn : u ∉ Submodule.span F {x}) (he : supp b u ∩ s ⊆ G) : 2 ≤ projDim c Z G := by
  have hp := span_pair_pencil (prev_singular h.flag.last.1) (mem_prev.mpr h.flag.product)
    h.flag.first.1 hu hn
  have hlt : Z ⊓ (evaluate c G).ker < nextKernel x ⊓ nextKernel u := by
    refine lt_of_le_not_ge (fun _ hv => ⟨h.right hv.1,h.B_local_kill he hv.1 hv.2⟩) ?_
    exact fun e => hz (e (show z ∈ nextKernel x ⊓ nextKernel u from ⟨h.flag.product,hu⟩)).1
  have hh := Submodule.finrank_lt_finrank_of_lt hlt
  rw [two_next,hp.next.dim] at hh
  have := projDim_add c Z G
  have := h.pair.dimZ
  omega

omit [Infinite F] in
theorem B_local_nonempty (hn : u ∉ Submodule.span F {x}) :
    (supp b u ∩ s).Nonempty := by
  by_contra hh
  apply hn
  apply h.flag.kerB h.six.law h.active.le
  exact mem_evaluate_ker.mpr fun i hi => notMem_supp.mp
    (fun hm => hh ⟨i,Finset.mem_inter.mpr ⟨hm,hi⟩⟩)

theorem B_local_three (hz : z ∉ Z) (hu : u ∈ prevKernel z)
    (hn : u ∉ Submodule.span F {x}) : 3 ≤ (supp b u ∩ s).card := by
  have := h.B_weight ((prev_singular h.flag.last.1).tangent
    (mem_prev.mpr h.flag.product) hu) rfl
  have := h.B_local_rank hz hu hn (Finset.Subset.refl _)
  obtain ⟨i,hi⟩ := h.B_local_nonempty hn
  have ha : 0 < projDim a W (supp b u ∩ s) := projDim_pos.mpr
    ⟨i,hi,h.active.ge (Finset.mem_inter.mp hi).2⟩
  have := projDim_mono a h.flag.left (supp b u ∩ s)
  omega

omit [Infinite F] in
theorem B_choose (g : SupportedB a b W z s i) :
    ∃ u ∈ liftB a b W z s i, u ∉ Submodule.span F {x} := by
  by_contra! hh
  have hm := Submodule.finrank_mono
    (show liftB a b W z s i ≤ Submodule.span F {x} from fun _ hu => hh _ hu)
  rw [g.pencil.dim,finrank_span_singleton h.flag.first.1] at hm
  omega

theorem B_group_rank (hz : z ∉ Z) (g : SupportedB a b W z s i) :
    2 ≤ projDim c Z (group a W i) := by
  obtain ⟨u,hu,hn⟩ := h.B_choose g
  exact h.B_local_rank hz hu.1 hn (short_local hu)

theorem B_group_three (hz : z ∉ Z) (g : SupportedB a b W z s i) :
    3 ≤ (group a W i).card := by
  obtain ⟨u,hu,hn⟩ := h.B_choose g
  exact (h.B_local_three hz hu.1 hn).trans (Finset.card_le_card (short_local hu))


end SixCut

end
end OctonionRank.RankTwenty
