module

public import OctonionRank.RankTwenty.MovingValue

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem RootAt.y_mem (e : RootAt a b x z I d y) : y ∈ cutKer a x (lanes I d) :=
  e.line.ge (Submodule.mem_span_singleton_self _)

theorem RootAt.missing (e : RootAt a b x z I d y) (hi : i ∈ supp a y) :
    i ∉ lanes I d := fun hj => mem_supp.mp hi (mem_evaluate_ker.mp e.y_mem.2 i hj)

namespace SilentFour
variable (h : SilentFour a b c x I)
include h

variable (e : RootAt a b x z I d y)
include e


theorem root_y : y ∈ sectionAt x z := ⟨e.y_mem.1,h.moving_kernel e.toMovingValue e.y_mem⟩

theorem root_point : Point y := ⟨e.neY,prev_singular h.base.1 _ e.y_mem.1⟩

theorem root_dim : finrank F (coreB y z) = 3 :=
  coreB_dim (h.root_point e) (mem_prev.mpr (mem_next.mp (h.root_y e).2)) e.cut.tip.1

theorem root_image : shortened b (prevKernel z) I (lanes I d) = coreB y z := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro u hu
    refine ⟨hu.1,mem_next.mpr (h.law.kerB (mem_evaluate_ker.mpr fun i hi => ?_))⟩
    exact (mem_short.mp hu).2 i (h.H_labels e.y_mem.1 hi) (e.missing hi)
  have f := h.moving_flag e.cut
  rw [h.root_dim e,f.B_short_exact h.law (h.moving_active e.cut).le h.silent e.mem]
  have hh := projDim_add a (sectionAt x z) (lanes I d)
  have hm := Submodule.finrank_mono (show sectionAt x z ⊓ (evaluate a (lanes I d)).ker ≤
    cutKer a x (lanes I d) from inf_le_inf f.left le_rfl)
  rw [e.line,finrank_span_singleton e.neY] at hm
  rw [f.dim] at hh
  omega

theorem root_off (hi : i ∈ I) (hd : i ∉ lanes I d) :
    nextKernel y ≤ (b i).ker := by
  apply e.cut.extend _ _ e.line e.neY (h.root_y e).2
  rw [← h.root_image e]
  exact fun _ hu => (mem_short.mp hu).2 _ hi hd

theorem root_kernel : (evaluate b (supp a y)).ker = nextKernel y :=
  le_antisymm (fun _ hu => mem_next.mpr (h.law.kerB hu))
    (fun _ hu => mem_evaluate_ker.mpr fun _ hi =>
      h.root_off e (h.H_labels e.y_mem.1 hi) (e.missing hi) hu)

theorem root_weight [Infinite F] (h₂ : (2 : F) ≠ 0) : (supp a y).card ≤ 5 := by
  have hh := used_ker_bound b (supp a y)
  rw [h.root_kernel e,Fintype.card_fin] at hh
  have := h.law.rot.four_fourteen h₂ _ (next_singular e.neY) (next_dim (h.root_point e))
  omega

theorem root_one_row (hi : i ∈ tangentLabels b x I) (hd : i ∉ lanes I d)
    (hu : u ∈ prevKernel z) (hb : b i u = 0) : u ∈ nextKernel y := by
  obtain ⟨v,hv,hn⟩ := mem_used.mp (e.cut.rows hi)
  have hr := cut_dim (prevKernel z) hv hn
  rw [prev_dim e.cut.tip] at hr
  have hl : coreB y z ≤ prevKernel z ⊓ (b i).ker :=
    le_inf inf_le_left (inf_le_right.trans (h.root_off e (Finset.mem_inter.mp hi).2 hd))
  have he := Submodule.eq_of_le_of_finrank_le hl (by rw [h.root_dim e]; omega)
  exact (he.ge ⟨hu,hb⟩).2

omit h in
theorem root_not_inf (g : GeneralCut a b x q) : y ∉ nextKernel q := by
  intro hu
  have he := g.avoid (lanes I d) (e.line.le.trans
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hu))
  exact e.neY ((Submodule.mem_bot F).mp (he.le e.y_mem))

end SilentFour

end
end OctonionRank.RankTwenty
