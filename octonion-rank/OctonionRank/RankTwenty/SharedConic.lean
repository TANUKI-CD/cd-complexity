module

public import OctonionRank.RankTwenty.SixRoots

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {d : I → F} {w' u' : Vec 8 F}

theorem Fits.add (hf : Fits a b d w u) (hg : Fits a b d w' u') :
    Fits a b d (w+w') (u+u') := by
  intro i
  rw [map_add,map_add,hf i,hg i,mul_add]

theorem Fits.sub_mul (hf : Fits a b d w u) (hg : Fits a b d w' u') (r : F) :
    Fits a b d (w-r • w') (u-r • u') := by
  intro i
  rw [map_sub,map_sub,map_smul,map_smul,hf i,hg i,smul_eq_mul,smul_eq_mul]
  ring

theorem ShortPair.fits_indep (p : ShortPair a b W Y I I)
    (hd : d ∈ multiplierSpace a b W Y I) (hn : d ≠ 0)
    (hw : w ∈ W) (hw' : w' ∈ W) (he : w' ∉ Submodule.span F {w})
    (hf : Fits a b d w u) (hg : Fits a b d w' u') : u' ∉ Submodule.span F {u} := by
  intro hm
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
  apply he
  refine Submodule.mem_span_singleton.mpr ⟨r,?_⟩
  by_contra hne
  have hne' := fit_nonzero (W.sub_mem hw' (W.smul_mem r hw)) (sub_ne_zero.mpr (Ne.symm hne))
    (hg.sub_mul hf r) (p.dimW.le.trans (p.full hd hn).ge)
  exact hne' (sub_eq_zero.mpr hr.symm)

theorem product_polarize (h2 : (2 : F) ≠ 0) (h₀ : zorn w u = 0)
    (h₁ : zorn w' u' = 0) (h₂ : zorn (w+w') (u+u') = 0)
    (he : zorn w u' = zorn w' u) : zorn w u' = 0 ∧ zorn w' u = 0 := by
  rw [zorn_add_left,zorn_add_right,zorn_add_right,h₀,h₁,zero_add,add_zero,← he,← two_smul F]
    at h₂
  have hh := (smul_eq_zero.mp h₂).resolve_left h2
  exact ⟨hh,he.symm.trans hh⟩

namespace Shared
variable [Infinite F] (h : Shared a b c x z I W Y Z)
include h

theorem zero_at_six (hw : w ∈ W) (hne : w ≠ 0) (hs : (supp a w).card = 6)
    (hu : u ∈ Y) (he : supp a w = supp b u) : zorn w u = 0 := by
  obtain ⟨v,hv,hn,hk⟩ := h.cy.point_six hw ⟨hne,h.flag.sing _ hw⟩ hs
  have hm := h.first.law.kerC hk
  rw [he] at hk
  have hn' : v ∉ Submodule.span F {z} := fun ht => h.z_out
    (span_nonzero_mem (Submodule.mem_span_singleton.mp ht).choose_spec.symm hn hv)
  have hp := span_pair_pencil (next_singular h.flag.first.1) (mem_next.mpr h.flag.product)
    h.flag.last.1 (h.cy.right hv) hn'
  exact hp.incident (mem_N_iff.mpr (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr (mem_next.mp (h.flag.right hw))))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr (mem_next.mp hm)))))
    (mem_P_iff.mpr (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr (mem_prev.mp (h.left hu))))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (h.first.law.rot.kerB hk))))

/-- At three roots on a pencil a proportional match gives zero product.
The polarization is symmetric. In odd characteristic it must vanish
on the whole pencil, which would put two independent matched vectors
in a single line. -/
theorem no_iso (hd : d ∈ multiplierSpace a b W Y I) (hn : d ≠ 0) : False := by
  obtain ⟨w,w',r⟩ := h.roots hd hn
  obtain ⟨u,hu,hf⟩ := fit_exists hd r.left
  obtain ⟨u',hu',hg⟩ := fit_exists hd r.right
  have h₀ := h.zero_at_six r.left r.first r.one hu
    (h.pair.fit_eq h.second_full hd hn r.left hu hf)
  have h₁ := h.zero_at_six r.right r.ne_second r.two hu'
    (h.pair.fit_eq h.second_full hd hn r.right hu' hg)
  have hw := W.add_mem r.left r.right
  have hy := Y.add_mem hu hu'
  have h₂ := h.zero_at_six hw r.ne_sum r.three hy
    (h.pair.fit_eq h.second_full hd hn hw hy (hf.add hg))
  obtain ⟨hl,hr⟩ := product_polarize h.first.two h₀ h₁ h₂
    (hf.symm_product hg h.first.law ((supp_subset r.left).trans h.cy.active.le)
      ((supp_subset r.right).trans h.cy.active.le))
  let R := Submodule.span F {w} ⊔ Submodule.span F {w'}
  have hp : Pencil R := span_pair_pencil h.flag.sing r.left r.first r.right r.second
  have hx : x ∈ commonN R := mem_N_iff.mpr (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (h.flag.left r.left))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (h.flag.left r.right)))
  have hm : u ∈ commonN R := mem_N_iff.mpr (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr h₀)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hr))
  have hm' : u' ∈ commonN R := mem_N_iff.mpr (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hl)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr h₁))
  have huv := fit_nonzero r.left r.first hf (h.pair.dimW.le.trans (h.pair.full hd hn).ge)
  have he := hp.next.inf_line hm huv hu fun hle => h.outside (hle hx)
  exact h.pair.fits_indep hd hn r.left r.right r.second hf hg (he.le ⟨hm',hu'⟩)

end Shared

end
end OctonionRank.RankTwenty
