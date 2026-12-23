module

public import OctonionRank.RankTwenty.SixOtherBounds

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem short_of_local (hu : u ∈ P) (he : supp b u ∩ s ⊆ G) : u ∈ shortened b P s G :=
  mem_short.mpr ⟨hu,fun _ hi hn => notMem_supp.mp
    (fun hm => hn (he (Finset.mem_inter.mpr ⟨hm,hi⟩)))⟩

theorem cancel_restriction (hu : u ∈ P) (hv : v ∈ P)
    (hne : v ∉ (evaluate b G).ker) (hr : projDim b P G ≤ 1) :
    ∃ t : F, u - t • v ∈ (evaluate b G).ker := by
  have hn : evaluate b G v ≠ 0 := fun he => hne (mem_ker.mpr he)
  have hh := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (show evaluate b G v ∈ P.map (evaluate b G) from Submodule.mem_map_of_mem hv))
    (by rw [finrank_span_singleton hn]; exact hr)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (hh.ge
    (show evaluate b G u ∈ P.map (evaluate b G) from Submodule.mem_map_of_mem hu))
  exact ⟨_,mem_ker.mpr (by rw [map_sub,map_smul,ht,sub_self])⟩

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


omit [Infinite F] in
theorem B_not_silent (hn : u ∉ Submodule.span F {x}) (hu : supp b u ∩ s ⊆ G) :
    u ∉ (evaluate b G).ker := by
  intro hk
  obtain ⟨k,hk'⟩ := h.B_local_nonempty hn
  exact mem_supp.mp (Finset.mem_inter.mp hk').1 (mem_evaluate_ker.mp hk _ (hu hk'))

variable (hz : z ∉ Z) (f : NullFlag Z y x) (hf : BackCut a b c x y I s W Z)
include hz f hf

omit [Infinite F] in
theorem opposite_nonzero (hj : j ∈ used c Z) (hu : u ∈ prevKernel z)
    (hn : u ∉ Submodule.span F {x}) (hs : supp b u ∩ s ⊆ group c Z i ∪ group c Z j) :
    ∃ k ∈ group c Z i, b k u ≠ 0 := by
  by_contra! h₀
  apply hn
  apply h.intrinsic_inter hz f hu
  refine BackCut.local_mem hf hj ?_
  intro k hk
  exact (Finset.mem_union.mp (hs hk)).resolve_left fun hi =>
    mem_supp.mp (Finset.mem_inter.mp hk).1 (h₀ k hi)

omit [Infinite F] in
theorem restriction_two (g : OtherB c b Z x y s i) (hj : j ∈ used c Z)
    (hu : u ∈ prevKernel z) (hn : u ∉ Submodule.span F {x})
    (hs : supp b u ∩ s ⊆ group c Z i ∪ group c Z j) :
    2 ≤ projDim b (shortened b (tangent x) s (group c Z i ∪ group c Z j)) (group c Z i) := by
  let T := shortened b (tangent x) s (group c Z i ∪ group c Z j)
  obtain ⟨r,hr,hr',hl⟩ := g.witness
  have hrT : r ∈ T := short_of_local ((next_singular f.first.1).tangent
    (mem_next.mpr f.product) hr) (hl.trans Finset.subset_union_left)
  have huT : u ∈ T := short_of_local ((prev_singular h.flag.last.1).tangent
    (mem_prev.mpr h.flag.product) hu) hs
  by_contra! hh
  obtain ⟨t,ht⟩ := cancel_restriction huT hrT (h.B_not_silent hr' hl) (Nat.le_of_lt_succ hh)
  have he : u - t • r ∈ nextKernel y := by
    apply BackCut.local_mem hf hj
    intro k hk
    have hm := short_local (T.sub_mem huT (T.smul_mem t hrT)) hk
    exact (Finset.mem_union.mp hm).resolve_left fun hi =>
      mem_supp.mp (Finset.mem_inter.mp hk).1 (mem_evaluate_ker.mp ht k hi)
  apply hn
  apply h.intrinsic_inter hz f hu
  simpa using (nextKernel y).add_mem he ((nextKernel y).smul_mem t hr)

theorem group_four_rank (hy : y ∉ W) (g : OtherB c b Z x y s i) (hj : j ∈ used c Z)
    (hsep : Disjoint (group c Z i) (group c Z j))
    (hu : u ∈ prevKernel z) (hn : u ∉ Submodule.span F {x})
    (hs : supp b u ∩ s ⊆ group c Z i ∪ group c Z j) :
    (group c Z i).card = 4 ∧ projDim a W (group c Z i) = 2 := by
  have := h.restriction_two hz f hf g hj hu hn hs
  have := h.other_weight hj ((group_sub _ _ _).trans h.Z_full.le) hsep
  have := h.other_rank f hy g
  have := h.other_four g.active
  omega


end SixCut

end
end OctonionRank.RankTwenty
