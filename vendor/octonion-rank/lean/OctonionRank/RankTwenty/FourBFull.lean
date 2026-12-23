module

public import OctonionRank.RankTwenty.FourOneC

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


theorem no_omitted (hs : s.card = 14) : omittedSpace a x (I \ s) = ⊥ := by
  have := h.whole.omitted_dim (show I \ s ⊆ I from Finset.sdiff_subset)
  have := h.holes
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem mixed (hs : s.card = 14) (hu : u ∈ prevKernel z) (hu' : u' ∈ prevKernel z)
    (hv : v ∈ nextKernel x) (hv' : v' ∈ nextKernel x)
    (hf : Fits a b δ p u) (hf' : Fits a b δ q u')
    (hg : Fits a c ε p v) (hg' : Fits a c ε q v') :
    partner u v' = partner u' v :=
  sub_eq_zero.mp ((Submodule.mem_bot F).mp ((h.no_omitted hs).le
    (h.mixed_off hu hu' hv hv' hf hf' hg hg')))

variable (hs : s.card = 14) (hd : δ ∈ multiplierSpace a b W (prevKernel z) s)
  (hr : projDim a W (lanes s δ) = 3)
  (he : ε ∈ multiplierSpace a c W (nextKernel x) s)
include hs hd hr he


theorem full_diagonal (hu : u ∈ prevKernel z) (hv : v ∈ nextKernel x)
    (hf : Fits a b δ p u) (hg : Fits a c ε p v) : partner u v = 0 := by
  by_cases hv' : v ∈ Submodule.span F {z}
  · exact off_zero hu hv'
  by_cases hu' : u ∈ Submodule.span F {x}
  · exact (partner_eq_zero _ _).mpr (mem_next.mpr (mem_prev.mp
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr (mem_next.mp hv)) hu')))
  apply (h.flag.planes_iff hu hu' hv hv').mpr
  symm
  apply Submodule.eq_of_le_of_finrank_le _ ((h.flag.B_plane hu hu').dim.le.trans
    (h.flag.C_plane hv hv').dim.ge)
  refine le_inf inf_le_left ?_
  rw [← h.flag.image_v hv hv']
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨w,hw,hf'⟩ := fit_onto hd (h.Bdim.le.trans hr.ge) ht
  obtain ⟨v',hv',hg'⟩ := fit_exists he hw
  rw [partnerR_apply,← h.mixed hs hu ht hv hv' hf hf' hg hg']
  exact partner_mem (prev_singular h.flag.last.1 _ hu) _

theorem full_central (hv : v ∈ nextKernel x) (hp : p ∈ W) (hg : Fits a c ε p v) :
    v ∈ Submodule.span F {z} := by
  obtain ⟨u,hu,hf⟩ := fit_exists hd hp
  rw [← commonN_three (prev_singular h.flag.last.1) (by rw [prev_dim h.flag.last]; decide)
    (mem_N_iff.mpr le_rfl) h.flag.last.1]
  apply mem_N.mpr
  intro t ht
  obtain ⟨q,hq,hf'⟩ := fit_onto hd (h.Bdim.le.trans hr.ge) ht
  obtain ⟨v',hv',hg'⟩ := fit_exists he hq
  have hh := h.full_diagonal hs hd hr he (Submodule.add_mem _ hu ht)
    (Submodule.add_mem _ hv hv') (hf.add hf') (hg.add hg')
  rw [partner_add,partner_sum_right,partner_sum_right,
    h.full_diagonal hs hd hr he hu hv hf hg,h.full_diagonal hs hd hr he ht hv' hf' hg',
    zero_add,add_zero,h.mixed hs hu ht hv hv' hf hf' hg hg',← two_smul F] at hh
  exact (partner_eq_zero _ _).mp ((smul_eq_zero.mp hh).resolve_left h.two)

theorem B_not_full [IsAlgClosed F] (hn : ε ≠ 0) : False := by
  have hl : fitImage a c W (nextKernel x) s ε ≤ Submodule.span F {z} := by
    intro v hv
    obtain ⟨hv,w,hw,hg⟩ := mem_fitImage.mp hv
    exact h.full_central hs hd hr he hv hw hg
  have hh := Submodule.finrank_mono hl
  rw [fitImage_dim he h.Cker,h.C_full hs he hn,finrank_span_singleton h.flag.last.1] at hh
  omega

end FourCut

end
end OctonionRank.RankTwenty
