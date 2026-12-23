module

public import OctonionRank.RankTwenty.FourPlane

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}
namespace FourCut
variable (h : FourCut a b c x z I s W)
include h


theorem symm_zero (hp : p ∈ W) (hq : q ∈ W)
    (hf : Fits a c ε p v) (hg : Fits a c ε q v') (he : q ∈ nextKernel v) :
    p ∈ nextKernel v' := by
  rw [mem_next,hf.symm_product_C hg h.whole.law ((supp_subset hp).trans h.active.le)
    ((supp_subset hq).trans h.active.le)]
  exact he

theorem outside_row (g : SupportedB a b W z s i) (hi : a i y ≠ 0)
    (hy : omittedSpace a x (I \ s) = Submodule.span F {y})
    (hw : w ∈ W ⊓ (a i).ker) (hv : v ∈ nextKernel x) (hf : Fits a c ε w v) :
    W ⊓ (a i).ker ≤ nextKernel v := by
  rcases h.row_alt g hv (h.row_fit hw.1 hf hw.2) with he|⟨q,hq,hq',_,hn⟩
  · exact he
  exact (hi (span_nonzero_mem (Submodule.mem_span_singleton.mp (hy.le hq)).choose_spec.symm
    hn (show q ∈ (a i).ker from hq'.2))).elim

variable (m : PlaneB a b W z δ y)
include m


theorem plane_kernel (hs : 13 ≤ s.card) (g : SupportedB a b W z s i) (hi : a i y ≠ 0)
    (hd : ε ∈ multiplierSpace a c W (nextKernel x) s)
    (hv : v ∈ nextKernel x) (hf : Fits a c ε y v) :
    v ∈ Submodule.span F {z} := by
  by_contra hn
  obtain ⟨hy,ho⟩ := h.plane_alt m hs hv hf hn
  obtain ⟨L,hL,hdL,hk⟩ := cut_space (d := 1) _ (h.flag.C_plane hv hn).dim.ge (a i)
  obtain ⟨q,hq,hq'⟩ := exists_nonzero_of_dim (W := L) (by omega)
  obtain ⟨hqw,hqv⟩ := hL hq
  obtain ⟨v',hv',hf'⟩ := fit_exists hd hqw
  have hvz := center_of_plane h.flag
    (h.outside_row g hi ho ⟨hqw,hk _ hq⟩ hv' hf') m.kill.1 hi
    (h.symm_zero m.kill.1 hqw hf hf' hqv)
  obtain ⟨u,hu,hg⟩ := fit_exists m.mem hqw
  have hnu : u ∉ Submodule.span F {x} := by
    intro hu'
    have he := hg.ker.mp ((Submodule.span_singleton_le_iff_mem _ _).mpr h.silent hu')
    have hqy := (m.line h.flag.dim).le ⟨hqw,he⟩
    exact hi (span_nonzero_mem (Submodule.mem_span_singleton.mp hqy).choose_spec.symm hq'
      (show q ∈ (a i).ker from hk q hq))
  apply hn
  rw [← h.flag.lineC,mem_P_iff]
  intro p hp
  obtain ⟨u',hu',hg'⟩ := fit_exists m.mem hp
  obtain ⟨r,hr,he⟩ := fit_exists hd hp
  apply h.symm_zero hp m.kill.1 he hf
  have hm := h.mixed_off hu hu' hv' hr hg hg' hf' he
  rw [off_zero hu' hvz,sub_zero,ho] at hm
  by_cases hz : partner u r = 0
  · exact h.flag.off_line hu hnu hr hz
      ⟨m.kill.1,mem_P.mp (m.kernel h.whole.law h.active) _ (hg.short hu)⟩
  exact span_nonzero_mem (Submodule.mem_span_singleton.mp hm).choose_spec.symm hz
    (partner_right (next_singular h.flag.first.1 _ hr) _)

theorem plane_image (hs : 13 ≤ s.card) (g : SupportedB a b W z s i) (hi : a i y ≠ 0)
    (hd : ε ∈ multiplierSpace a c W (nextKernel x) s) :
    fitImage a c W (nextKernel x) s ε ≤ prevKernel y := by
  obtain ⟨v,hv,hf⟩ := fit_exists hd m.kill.1
  have hm := h.plane_kernel m hs g hi hd hv hf
  rw [← h.flag.lineC] at hm
  intro u hu
  obtain ⟨_,p,hp,hg⟩ := mem_fitImage.mp hu
  exact mem_prev.mpr (mem_next.mp (h.symm_zero m.kill.1 hp hf hg (mem_next.mpr (mem_P.mp hm p hp))))

end FourCut

end
end OctonionRank.RankTwenty
