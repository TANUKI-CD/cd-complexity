module

public import OctonionRank.RankTwenty.SixCentral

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

variable (f : NullFlag Z y x)
include f

variable (r : FullFit a c W Z s d)
include r


theorem full_matched_core (he : e ∈ multiplierSpace a b W (prevKernel z) s)
    (hw : w ∈ W) (hu : u ∈ prevKernel z) (hg : Fits a b e w u) : u ∈ coreB y z := by
  obtain ⟨v,hv,hf⟩ := fit_exists r.mem hw
  exact ⟨hu,f.match_C h.six.law.rot.rot h.six.two h.Z_full (match_comp (h.full_inverse r) he)
    hv ((hf.reverse (h.full_live r)).comp hg)⟩

theorem full_center_silent (he : e ∈ multiplierSpace a b W (prevKernel z) s)
    (hg : Fits a b e y u) : u ∈ (evaluate b s).ker := by
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr h.silent
  rw [← h.flag.lineB]
  apply mem_N.mpr
  intro w hw
  obtain ⟨u',hu',hg'⟩ := fit_exists he hw
  rw [hg'.symm_product hg h.six.law ((supp_subset hw).trans h.active.le)
    ((supp_subset (h.y_mem f)).trans h.active.le)]
  exact (h.full_matched_core f r he hw hu' hg').2

theorem full_core (he : e ∈ multiplierSpace a b W (prevKernel z) s)
    (hr : projDim a W (lanes s e) = 2) :
    coreB y z = shortened b (prevKernel z) s (lanes s e) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro u hu
    obtain ⟨w,hw,hg⟩ := fit_inverse he (h.flag.B_short_rank h.six.law h.active.le h.silent _) hu
    exact h.full_matched_core f r he hw hu.1 hg
  rw [h.common_dim f,h.flag.B_short_exact h.six.law h.active.le h.silent he,hr]

theorem full_core_silent : coreB y z ≤ (evaluate b (supp a y)).ker := by
  obtain ⟨e,he,hr⟩ := h.flag.B_two h.six.law h.active h.silent h.B_at_least_two
  obtain ⟨u,_,hg⟩ := fit_exists he (h.y_mem f)
  have hh := hg.ker.mp (h.full_center_silent f r he hg)
  rw [h.full_core f r he hr]
  exact short_kernel ((supp_subset (h.y_mem f)).trans h.active.le) (supp_disjoint.mpr hh)

theorem full_active_bound :
    2 ≤ projDim b (prevKernel z ⊔ nextKernel y) (supp a y) := by
  have hl : (evaluate b (supp a y)).ker ≤ coreB y z := by
    intro u hu
    refine ⟨?_,h.six.law.kerB hu⟩
    rw [h.center_support f r] at hu
    exact h.six.law.rot.rot.kerC hu
  have hi := Submodule.finrank_mono
    ((show (prevKernel z ⊔ nextKernel y) ⊓ (evaluate b (supp a y)).ker ≤
      (evaluate b (supp a y)).ker from inf_le_right).trans hl)
  have hd := h.common_dim f
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (prevKernel z) (nextKernel y)
  rw [prev_dim h.flag.last,next_dim f.first,← coreB,hd] at hh
  have := projDim_add b (prevKernel z ⊔ nextKernel y) (supp a y)
  omega

omit f in
theorem full_diagonal :
    ∃ w ∈ W, ∃ v ∈ Z, Fits a c d w v ∧ zorn v w ≠ 0 := by
  by_contra! hh
  have hl : Z ≤ Submodule.span F {z} := by
    rw [← h.flag.lineC]
    intro v hv
    obtain ⟨w,hw,hf⟩ := h.full_onto r hv
    apply mem_P.mpr
    intro w' hw'
    obtain ⟨v',hv',hg⟩ := fit_exists r.mem hw'
    exact (product_polarize h.six.two (hh _ hw _ hv hf) (hh _ hw' _ hv' hg)
      (hh _ (W.add_mem hw hw') _ (Z.add_mem hv hv') (hf.add hg))
      (h.full_symm hw hw' hf hg).symm).1
  have hm := Submodule.finrank_mono hl
  rw [h.pair.dimZ,finrank_span_singleton h.flag.last.1] at hm
  omega


end SixCut

end
end OctonionRank.RankTwenty
