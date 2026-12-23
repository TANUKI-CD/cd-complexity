module

public import OctonionRank.RankTwenty.SixOneOutside

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


/-- The C matches all take the first common point of Z into Z. -/
def InsideAt (a c : Factors F) (W Z : Space F) (x y : Vec 8 F) (s : LabelSet) : Prop :=
  ∀ d ∈ multiplierSpace a c W (nextKernel x) s, ∀ v ∈ nextKernel x, Fits a c d y v → v ∈ Z

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (f : NullFlag Z y x)
include f


theorem back : BackCut a b c x y I s W Z :=
  ⟨h.six.reverse,by rw [conjugate_cut,h.Zdef],by rw [conjugate_cut,h.Wdef],
    by rw [conjugate_used,h.Z_full],f.dual_flag⟩

theorem back_outside : ∃ i, OtherB c b Z x y s i ∧ c i z ≠ 0 := by
  obtain ⟨i,g,hi⟩ := (h.back f).one_outside h.flag.dual_flag
  rw [pull_apply,conj_twice] at hi
  exact ⟨i,BackCut.transfer (h.back f) g,hi⟩

theorem other_center (g : OtherB c b Z x y s i) (hi : c i z ≠ 0) :
    W ⊓ (evaluate a (group c Z i)).ker ≤ Submodule.span F {y} := by
  rw [← f.lineB]
  intro w hw
  apply mem_N_iff.mpr
  have hh := add_line_eq (show Z ⊓ (c i).ker ≤ Z from inf_le_left)
    (cut_dim Z h.singular_pairing hi) h.singular_pairing (fun h' => hi h'.2)
  exact hh.ge.trans (sup_le (h.off_other f g hw.1 hw.2)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr (mem_next.mp (h.flag.right hw.1)))))

theorem other_dim (g : OtherB c b Z x y s i) (hi : c i z ≠ 0) :
    2 ≤ projDim a W (group c Z i) := by
  have hh := Submodule.finrank_mono (h.other_center f g hi)
  rw [finrank_span_singleton f.first.1] at hh
  have := projDim_add a W (group c Z i)
  have := h.flag.dim
  omega

theorem other_visible (g : OtherB c b Z x y s i) (hi : c i z ≠ 0)
    (hG : group c Z i ⊆ lanes s d) (hd : d ∈ multiplierSpace a c W (nextKernel x) s) :
    y ∈ (evaluate a (group c Z i)).ker ∧ 2 ≤ projDim c (nextKernel x) (group c Z i) := by
  have hh := (match_subrank hd hG).trans (projDim_mono c (short_le _ _ _ _) _)
  refine ⟨?_,(h.other_dim f g hi).trans hh⟩
  have hl := Submodule.finrank_mono (inf_le_inf h.right
    (le_refl (evaluate c (group c Z i)).ker))
  have hu := projDim_add c Z (group c Z i)
  rw [group_one_rank g.active,h.pair.dimZ] at hu
  have hr := projDim_add c (nextKernel x) (group c Z i)
  rw [next_dim h.flag.first] at hr
  have he := Submodule.eq_of_le_of_finrank_le (h.other_center f g hi) (by
    rw [finrank_span_singleton f.first.1]
    have := projDim_add a W (group c Z i)
    have := h.flag.dim
    omega)
  exact (he.ge (Submodule.mem_span_singleton_self _)).2

theorem inside_of_visible (g : OtherB c b Z x y s i) (hi : c i z ≠ 0)
    (hG : group c Z i ⊆ lanes s d) (hd : d ∈ multiplierSpace a c W (nextKernel x) s) :
    InsideAt a c W Z x y s := by
  obtain ⟨hk,hr⟩ := h.other_visible f g hi hG hd
  intro e _ v hv hf
  have hl : Submodule.span F {v} ≤ (evaluate c (group c Z i)).ker := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    apply mem_evaluate_ker.mpr
    intro j hj
    rw [fits_iff.mp hf j (h.Z_full.le (group_sub _ _ _ hj)),mem_evaluate_ker.mp hk _ hj,mul_zero]
  by_contra hn
  have hh := projDim_sup_le c Z (Submodule.span F {v}) (group c Z i)
  rw [add_line_eq h.right (by rw [h.pair.dimZ,next_dim h.flag.first]) hv hn,
    group_one_rank g.active,projDim_of_zero hl] at hh
  omega

theorem inside_of_high (hd : d ∈ multiplierSpace a c W (nextKernel x) s)
    (hr : 3 ≤ projDim a W (lanes s d)) : InsideAt a c W Z x y s := by
  obtain ⟨i,g,hi⟩ := h.one_outside f
  obtain ⟨w,hw,hn,h₀,v,hv,hg⟩ := h.source_kill hd i
  have hc := h.outside_value f g hi hv hw h₀ hg
  have hv' := fit_nonzero hw hn hg (h.flag.dim.le.trans hr)
  obtain ⟨j,g',hj⟩ := h.back_outside f
  apply h.inside_of_visible f g' hj _ hd
  have he := supp_span_eq c hv' hc
  intro k hk
  apply short_local (hg.short (h.right hv))
  rw [he]
  exact Finset.mem_inter.mpr ⟨group_subset_supp h.singular_pairing (mem_supp.mpr hj) hk,
    h.Z_full.le (group_sub _ _ _ hk)⟩


end SixCut

end
end OctonionRank.RankTwenty
