module

public import OctonionRank.RankTwenty.GeneralCut

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


structure SilentFour (a b c : Factors F) (x : Vec 8 F) (I : LabelSet) : Prop where
  law : Law a b c
  base : Point x
  active : used a (prevKernel x) = I
  silent : x ∈ (evaluate b I).ker

theorem Law.thirteen_silent [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (hx : Point x) (he : used a (prevKernel x) = I) (hi : I.card = 13) :
    SilentFour a b c x I := by
  refine ⟨h,hx,he,mem_evaluate_ker.mpr ?_⟩
  intro i hI
  by_contra hn
  let f : Factors F := fun j => b j - (b j x / b i x) • b i
  have hs := h.active (prevKernel x)
  rw [he] at hs
  have hh : OnSpace (prevKernel x) (I.erase i) a f (pull c trEquiv) := by
    intro v hv u z
    have hz := hs _ hv x z
    have h₀ : tri v x z = 0 := by rw [tri,mem_prev.mp hv]; simp [dot]
    have he' := hs _ hv u z
    have hh : tri v u z = ∑ j ∈ I, a j v * f j u * pull c trEquiv j z := by
      rw [he']
      conv_lhs => rw [← sub_zero (∑ j ∈ I, a j v * b j u * pull c trEquiv j z),
        ← mul_zero (b i u / b i x),← h₀,hz,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      ring
    rw [hh,← Finset.add_sum_erase _ _ hI]
    simp [f,div_self hn]
  have hl := hh.thirteen h2 (prev_singular hx.1) (prev_dim hx)
  rw [Finset.card_erase_of_mem hI] at hl
  omega

namespace SilentFour
variable (s₀ : SilentFour a b c x I)
include s₀

theorem kerB : (evaluate b I).ker = Submodule.span F {x} := by
  have h := s₀.silent
  rw [← s₀.active] at h ⊢
  exact s₀.law.prevB s₀.base h

theorem kerC : (evaluate c I).ker = ⊥ := by
  rw [← s₀.active]
  exact s₀.law.prevC s₀.base

theorem ranks : localRank b I = 7 ∧ localRank c I = 8 := by
  have h := s₀.silent
  rw [← s₀.active] at h ⊢
  exact s₀.law.prev_ranks s₀.base h

theorem shortC : (evaluate c Iᶜ).ker ≤ nextKernel x :=
  fun _ hv => s₀.law.rot.disjoint ((supp_disjoint.mpr s₀.silent).mono_right
    ((supp_subset hv).trans (ker_on_compl c I)))

theorem C_dim : projDim c (nextKernel x) I = 4 := by
  have := projDim_add c (nextKernel x) I
  rwa [s₀.kerC,inf_bot_eq,finrank_bot,add_zero,next_dim s₀.base] at this

theorem H_dim : projDim b (tangent x) I = 6 := by
  have hl : (evaluate b I).ker ≤ tangent x := by
    rw [s₀.kerB]
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    obtain ⟨v,hv,hn⟩ := exists_nonzero_of_dim (W := nextKernel x) (by rw [next_dim s₀.base]; decide)
    exact (prev_singular hn).tangent (show x ∈ prevKernel v from hv) hv
  have hh := dim_map_of_le _ hl
  rw [s₀.kerB,finrank_span_singleton s₀.base.1,tangent_dim s₀.base.1] at hh
  unfold projDim
  omega

theorem H_labels (hu : u ∈ prevKernel x) : supp a u ⊆ I :=
  (supp_subset hu).trans s₀.active.le

theorem cut_koszul [Infinite F] (h2 : (2 : F) ≠ 0) (g : GeneralCut a b x z) :
    30 ≤ matchDim a b (sectionAt x z) (prevKernel z) I +
      matchDim a c (sectionAt x z) (nextKernel x) I + 2*I.card := by
  obtain ⟨e⟩ := frame_exists _ g.sing g.dim
  have hB := commonN_three g.sing g.dim.ge
    (mem_N_iff.mpr (show sectionAt x z ≤ prevKernel x from inf_le_left)) g.base.1
  have hC := commonP_three g.sing g.dim.ge
    (mem_P_iff.mpr (show sectionAt x z ≤ nextKernel z from inf_le_right)) g.tip.1
  have hx := (kernel_span_eq (e.commonN_eq.symm.trans hB)).1
  have hz := (kernel_span_eq (e.commonP_eq.symm.trans hC)).2
  have hh := s₀.law.koszul h2 e
  rw [hx,hz,g.full,s₀.active,s₀.ranks.1,s₀.ranks.2] at hh
  omega

end SilentFour

end
end OctonionRank.RankTwenty
