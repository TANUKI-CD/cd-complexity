module

public import OctonionRank.RankTwenty.SixRegular

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem Fits.reverse (hf : Fits a c d w v) (hd : ∀ i, d i ≠ 0) :
    Fits c a d⁻¹ v w := by
  intro i
  rw [Pi.inv_apply,hf i,inv_mul_cancel_left₀ (hd i)]

structure FullFit (a c : Factors F) (W Z : Space F) (s : LabelSet) (d : s → F) : Prop where
  mem : d ∈ multiplierSpace a c W Z s
  ne : d ≠ 0

def coreB (y z : Vec 8 F) := prevKernel z ⊓ nextKernel y

theorem coreB_dim (hy : Point y) (hz : z ∈ prevKernel y) (hn : z ≠ 0) :
    finrank F (coreB y z) = 3 := by
  rw [coreB,inf_comm,pair_inter_next hy hz hn]

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem paired_full : ShortPair a c W Z s s := by
  have hp := h.pair
  rw [← h.full] at hp
  exact hp

theorem A_ker : (evaluate a s).ker = ⊥ := by
  obtain ⟨_,_,f,_⟩ := h.opposite
  have he := f.C_eight
  rw [localRank_pull] at he
  have := localRank_add8 a s
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem A_eight : localRank a s = 8 := by
  have hh := localRank_add8 a s
  rwa [h.A_ker,finrank_bot,add_zero] at hh

variable (f : NullFlag Z y x)
include f


theorem y_mem : y ∈ W := by
  rw [h.flag.space]
  exact ⟨f.product,f.left h.singular_pairing⟩

theorem common_dim : finrank F (coreB y z) = 3 :=
  coreB_dim f.first (f.left h.singular_pairing) h.flag.last.1

omit [Infinite F] in
theorem common_x : x ∈ coreB y z := ⟨h.flag.product,f.product⟩

omit f [Infinite F] in
theorem central_fit (hw : w ∈ W) (hev : v ∈ Submodule.span F {z})
    (hf : Fits a c d w v)
    (hu : u ∈ W) (hg : Fits a c d u v') : zorn v' w = 0 := by
  rw [hf.symm_product_C hg h.six.law ((supp_subset hw).trans h.active.le)
    ((supp_subset hu).trans h.active.le)]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr (show z ∈ prevKernel u from h.flag.right hu) hev

variable (r : FullFit a c W Z s d)
include r


omit f in
theorem full_onto (hv : v ∈ Z) : ∃ w ∈ W, Fits a c d w v :=
  fit_onto r.mem (h.pair.dim.le.trans (h.pair.full r.mem r.ne).ge) hv

omit f in
theorem full_ne (hw : w ∈ W) (hn : w ≠ 0) (hf : Fits a c d w v) : v ≠ 0 :=
  fit_nonzero hw hn hf (h.flag.dim.le.trans (h.pair.full r.mem r.ne).ge)

omit f in
theorem full_live (i : s) : d i ≠ 0 := h.paired_full.all_nonzero h.Z_full r.mem r.ne i

omit f in
theorem full_inverse : d⁻¹ ∈ multiplierSpace c a Z W s := by
  apply fits_choose
  intro v hv
  obtain ⟨w,hw,hf⟩ := h.full_onto r hv
  exact ⟨w,hw,hf.reverse (h.full_live r)⟩

omit f in
theorem full_equal (hw : w ∈ W) (hv : v ∈ Z) (hf : Fits a c d w v) :
    supp a w = supp c v := h.paired_full.fit_eq h.Z_full r.mem r.ne hw hv hf

omit f [Infinite F] r in
theorem full_symm (hw : w ∈ W) (hw' : w' ∈ W) (hf : Fits a c d w v) (hg : Fits a c d w' v') :
    zorn v' w = zorn v w' :=
  hf.symm_product_C hg h.six.law ((supp_subset hw).trans h.active.le)
    ((supp_subset hw').trans h.active.le)

theorem full_center (hf : Fits a c d y v) : v ∈ Submodule.span F {z} := by
  rw [← h.flag.lineC]
  apply mem_P.mpr
  intro w hw
  obtain ⟨v',hv',hg⟩ := fit_exists r.mem hw
  rw [h.full_symm hw (h.y_mem f) hg hf]
  exact f.left hv'

theorem center_support : supp a y = supp c z := by
  obtain ⟨v,hv,hf⟩ := fit_exists r.mem (h.y_mem f)
  exact (h.full_equal r (h.y_mem f) hv hf).trans
    (supp_span_eq _ (h.full_ne r (h.y_mem f) f.first.1 hf) (h.full_center f r hf))


end SixCut

end
end OctonionRank.RankTwenty
