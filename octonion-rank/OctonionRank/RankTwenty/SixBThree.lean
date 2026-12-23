module

public import OctonionRank.RankTwenty.FitImage

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {l : Fin 3 → Labels} {r : Fin 3 → Vec 8 F} {d : s → F}

structure BThree (a b : Factors F) (W : Space F) (z : Vec 8 F) (s : LabelSet)
    (l : Fin 3 → Labels) (r : Fin 3 → Vec 8 F) : Prop where
  basis : LabelBasis a W l r
  supported : ∀ i, SupportedB a b W z s (l i)

theorem hyperplane_diff (hle : Z ≤ P) (hd : finrank F Z + 1 = finrank F P)
    (hu : u ∈ P) (hn : u ∉ Z) (hv : v ∈ P) : ∃ t : F, v - t • u ∈ Z := by
  obtain ⟨m,hm,n,hn',hh⟩ := Submodule.mem_sup.mp ((add_line_eq hle hd hu hn).ge hv)
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hn'
  exact ⟨t,by rwa [← hh,add_sub_cancel_right]⟩

theorem trim_line (hn : u ∉ Z) :
    (Z ⊓ Y ⊔ Submodule.span F {u}) ⊓ Z ≤ Y := by
  intro v hv
  obtain ⟨w,hw,m,hm,he⟩ := Submodule.mem_sup.mp hv.1
  have hm' : m ∈ Z := by simpa [← he] using Z.sub_mem hv.2 hw.1
  by_cases hz : m = 0
  · rw [← he,hz,add_zero]
    exact hw.2
  exact (hn (span_nonzero_mem (Submodule.mem_span_singleton.mp hm).choose_spec.symm hz hm')).elim

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem always_pinned (i : Labels) : Pinned a b c W Z z s i := by
  intro v hv
  apply mem_N.mpr
  intro u hu
  apply h.six.law.rot.disjoint
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  have hm := short_local hu (Finset.mem_inter.mpr ⟨hj,h.Z_full.le (supp_subset hv.1 hj')⟩)
  exact mem_supp.mp hj' (mem_evaluate_ker.mp hv.2 j hm)

theorem off_B (g : SupportedB a b W z s i) (hv : v ∈ Z)
    (hk : v ∈ (evaluate c (group a W i)).ker) : W ⊓ (a i).ker ≤ nextKernel v :=
  g.incident h.six.law h.active h.flag.dim (h.always_pinned i ⟨hv,hk⟩)

omit [Infinite F] in
theorem B_three (ht : 3 ≤ matchDim a b W (prevKernel z) s) :
    ∃ l r, BThree a b W z s l r := by
  rw [← h.active] at ht
  obtain ⟨p⟩ := pick_on ht
  rw [h.active] at p
  obtain ⟨r,hr⟩ := label_basis a W (fun j => (p.p j : Labels)) h.flag.dim
    (fun _ hw hh => h.B_pivot_zero p hw hh)
  exact ⟨_,r,hr,h.B_pivot p⟩

theorem off_fit (g : SupportedB a b W z s i) (hv : v ∈ Z) (hw : w ∈ W)
    (hf : Fits a c d w v) (he : a i w = 0) : W ⊓ (a i).ker ≤ nextKernel v := by
  apply h.off_B g hv
  refine mem_evaluate_ker.mpr fun k hk => ?_
  rw [fits_iff.mp hf k (h.active.le (group_sub _ _ _ hk)),group_kill hw he hk,mul_zero]

variable (e : BThree a b W z s l r)
include e

theorem off_fit_two {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) (hv : v ∈ Z)
    (hf : Fits a c d (r i) v) : zorn v (r j) = 0 :=
  h.off_fit (e.supported k) hv (e.basis.mem i) hf (e.basis.off hki)
    ⟨e.basis.mem j,e.basis.off hkj⟩

theorem fit_basis_Z (i : Fin 3) (hv : v ∈ Z) (hf : Fits a c d (r i) v) :
    v ∈ Submodule.span F {z} := by
  rw [← h.flag.lineC,mem_P_iff]
  apply e.basis.contains
  intro j
  obtain ⟨k,m,hik,him,hkm⟩ := three_away i
  by_cases hh : k = j
  · exact h.off_fit_two e him.symm (by omega : m ≠ j) hv hf
  exact h.off_fit_two e hik.symm hh hv hf

/-- For a B basis of supported vectors the intersection of any
opposing match image with Z is contained in the central line. -/
theorem fit_image_Z (hd : d ∈ multiplierSpace a c W (nextKernel x) s) :
    fitImage a c W (nextKernel x) s d ⊓ Z ≤ Submodule.span F {z} := by
  rw [← h.flag.lineC]
  intro v hv
  apply mem_P_iff.mpr
  apply e.basis.contains
  intro i
  obtain ⟨u,hu,hi⟩ := fit_exists hd (e.basis.mem i)
  by_cases hn : u ∈ Z
  · obtain ⟨_,w,hw,hf⟩ := mem_fitImage.mp hv.1
    have hh := h.fit_basis_Z e i hn hi
    rw [← h.flag.lineC] at hh
    exact mem_next.mpr ((hi.symm_product_C hf h.six.law
      ((supp_subset (e.basis.mem i)).trans h.active.le)
      ((supp_subset hw).trans h.active.le)).trans (mem_P.mp hh w hw))
  let T := Z ⊓ prevKernel (r i) ⊔ Submodule.span F {u}
  have hl : fitImage a c W (nextKernel x) s d ≤ T := by
    apply e.basis.fitImage_le h.C_ker
    intro j
    obtain ⟨w,hw,hj⟩ := fit_exists hd (e.basis.mem j)
    obtain ⟨q,hq⟩ := hyperplane_diff h.right (by rw [h.pair.dimZ,next_dim h.flag.first]) hu hn hw
    obtain ⟨k,m,hik,him,hkm⟩ := three_away i
    obtain ⟨l',hl',hlj⟩ : ∃ l' : Fin 3, l' ≠ i ∧ l' ≠ j := by
      by_cases hh : k = j
      · exact ⟨m,him.symm,by omega⟩
      exact ⟨k,hik.symm,hh⟩
    have ha : a (l l') (r j - q • r i) = 0 := by
      rw [map_sub,map_smul,e.basis.off hl',e.basis.off hlj,smul_zero,sub_zero]
    have hm := h.off_fit (e.supported l') hq (W.sub_mem (e.basis.mem j)
      (W.smul_mem q (e.basis.mem i))) (hj.sub_mul hi q) ha
    refine ⟨w,?_,hj⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨hq,mem_prev.mpr (mem_next.mp (hm
      ⟨e.basis.mem i,e.basis.off hl'⟩))⟩,_,Submodule.mem_span_singleton.mpr ⟨q,rfl⟩,
      sub_add_cancel _ _⟩
  exact mem_next.mpr (mem_prev.mp (trim_line (Y := prevKernel (r i)) hn ⟨hl hv.1,hv.2⟩))

theorem C_small (hd : d ∈ multiplierSpace a c W (nextKernel x) s) :
    projDim a W (lanes s d) ≤ 2 := by
  have hh := dim_inf_in (fitImage_le a c W (nextKernel x) s d) h.right
  rw [fitImage_dim hd h.C_ker,h.pair.dimZ,next_dim h.flag.first] at hh
  have hl := Submodule.finrank_mono (h.fit_image_Z e hd)
  rw [finrank_span_singleton h.flag.last.1] at hl
  omega

theorem C_two_small (p : PivotsOn a c W (nextKernel x) s 2) (i : Fin 2) :
    projDim a W (lanes s (p.d i)) ≤ 1 := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, j ≠ i := by
    by_cases hi : i = 0
    · exact ⟨1,by omega⟩
    exact ⟨0,Ne.symm hi⟩
  obtain ⟨d,hd,he⟩ := exists_full_lanes (p.mem j) (p.mem i)
  have hh := h.C_line_small (h.C_small e hd)
  rw [he] at hh
  have := p.add_lane (p.p_notin hj)
  have := (match_short_rank (p.mem i)).trans (projDim_le_dim _ _ _)
  omega

end SixCut

end
end OctonionRank.RankTwenty
