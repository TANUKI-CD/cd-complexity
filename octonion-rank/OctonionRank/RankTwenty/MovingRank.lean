module

public import OctonionRank.RankTwenty.MovingFirst

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem prev_le_tangent (hz : z ∈ nextKernel x) (hn : z ≠ 0) :
    prevKernel z ≤ tangent x :=
  (prev_singular hn).tangent (mem_prev.mpr (mem_next.mp hz))

theorem next_le_tangent (hy : y ∈ prevKernel x) (hn : y ≠ 0) :
    nextKernel y ≤ tangent x :=
  (next_singular hn).tangent (mem_next.mpr (mem_prev.mp hy))

theorem ker_tangentLabels (hu : u ∈ tangent x)
    (he : ∀ i ∈ tangentLabels b x I, b i u = 0) : u ∈ (evaluate b I).ker := by
  apply mem_evaluate_ker.mpr
  intro i hi
  by_contra hn
  exact hn (he i (Finset.mem_inter.mpr ⟨mem_used.mpr ⟨u,hu,hn⟩,hi⟩))

theorem two_span_le {n : ℕ} (hx : x ∈ P) (hn : x ≠ 0) (hy : y ∈ P)
    (hn' : y ∉ Submodule.span F {x}) (hd : finrank F P ≤ n) : 2 ≤ n := by
  have hh := Submodule.finrank_mono (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hy))
  rw [span_grow hn',finrank_span_singleton hn] at hh
  exact hh.trans hd

namespace SilentFour
variable (h : SilentFour a b c x I)
include h


theorem tangent_many [Infinite F] (h₂ : (2 : F) ≠ 0) (hc : I.card = 14) :
    9 ≤ (tangentLabels b x I).card := by
  obtain ⟨z,hz,hn⟩ := exists_nonzero_of_dim (W := nextKernel x) (by rw [next_dim h.base]; decide)
  have hp : Point z := ⟨hn,next_singular h.base.1 _ hz⟩
  have := h.law.rot.four_fourteen h₂ _ (prev_singular hn) (prev_dim hp)
  have hh := Finset.card_union_add_card_inter (used b (prevKernel z)) I
  have hu := Finset.card_le_univ (used b (prevKernel z) ∪ I)
  rw [Fintype.card_fin] at hu
  exact le_trans (by omega : 9 ≤ (used b (prevKernel z) ∩ I).card) (Finset.card_le_card
    (Finset.inter_subset_inter (used_mono (prev_le_tangent hz hn)) (Finset.Subset.refl _)))

variable (g : GeneralCut a b x q) (hd : d ∈ multiplierSpace a b (sectionAt x q) (prevKernel q) I)
  (hn : d ≠ 0)
include g hd hn

theorem full_cut_live (i : I) (hi : (i : Labels) ∈ tangentLabels b x I) : d i ≠ 0 := by
  obtain ⟨u,hu,hb⟩ := mem_used.mp (g.rows (Finset.mem_inter.mp hi).1)
  obtain ⟨w,_,hf⟩ := fit_onto hd ((h.cutB_dim g).le.trans (h.cutB_full g hd hn).ge) hu
  intro he
  exact hb (by rw [hf i,he,zero_mul])

theorem full_cut_ne (hw : w ∈ sectionAt x q) (hw' : w ≠ 0)
    (hf : Fits a b d w v) : v ∉ Submodule.span F {x} := by
  intro he
  have hm := dim_pos_mem (show w ∈ sectionAt x q ⊓ (evaluate a (lanes I d)).ker from
    ⟨hw,hf.ker.mp (h.kerB.ge he)⟩) hw'
  have hh := projDim_add a (sectionAt x q) (lanes I d)
  rw [h.cutB_full g hd hn,g.dim] at hh
  omega

theorem root_pin {e : I → F} (f : RootAt a b x z I e y) :
    finrank F (cutKer a x (supp a y ∩ tangentLabels b x I)) ≤ 1 := by
  let P := cutKer a x (supp a y ∩ tangentLabels b x I)
  have hl : P ⊓ sectionAt x q = ⊥ := by
    apply bot_unique
    intro w hw
    obtain ⟨u,hu,hf⟩ := fit_exists hd hw.2
    apply (Submodule.mem_bot F).mpr
    by_contra h₀
    have hh : u ∈ nextKernel y := by
      rw [← h.root_kernel f]
      apply mem_evaluate_ker.mpr
      intro i hi
      by_contra hb
      have his := h.H_labels f.y_mem.1 hi
      have hit : i ∈ tangentLabels b x I := Finset.mem_inter.mpr
        ⟨mem_used.mpr ⟨u,prev_le_tangent g.incident g.tip.1 hu,hb⟩,his⟩
      exact hb (by rw [fits_iff.mp hf i his,mem_evaluate_ker.mp hw.1.2 _
        (Finset.mem_inter.mpr ⟨hi,hit⟩),mul_zero])
    exact h.full_cut_ne g hd hn hw.2 h₀ hf (h.root_center f g hh hu)
  have hh := dim_inf_in (show P ≤ prevKernel x from inf_le_left)
    (show sectionAt x q ≤ prevKernel x from inf_le_left)
  rw [g.dim,prev_dim h.base,hl,finrank_bot] at hh
  change finrank F P ≤ 1
  omega

end SilentFour

end
end OctonionRank.RankTwenty
