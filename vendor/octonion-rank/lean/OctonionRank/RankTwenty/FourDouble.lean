module

public import OctonionRank.RankTwenty.FourTwoRows

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}
namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


theorem central_group (hd : δ ∈ multiplierSpace a c W (nextKernel x) s) (hne : δ ≠ 0)
    (hl : fitImage a c W (nextKernel x) s δ ≤ Submodule.span F {z}) :
    ∃ i ∈ used a W, z ∈ liftC a c W x s i := by
  have hr := Submodule.finrank_mono hl
  rw [finrank_span_singleton h.flag.last.1,fitImage_dim hd h.Cker] at hr
  obtain ⟨i,hi⟩ := lanes_nonempty hne
  have ha := h.active.ge (lanes_sub _ _ hi)
  have hg := rank_one_in_group ((lanes_sub _ _).trans h.active.ge) hi hr
  obtain ⟨w,hw,hn⟩ := mem_used.mp ha
  obtain ⟨v,hv,hf⟩ := fit_exists hd hw
  have hm := hl (mem_fitImage.mpr ⟨hv,w,hw,hf⟩)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨his,hdi⟩ := mem_lanes.mp hi
  have hnv : v ≠ 0 := fun hh => mul_ne_zero hdi hn
    ((fits_iff.mp hf i his).symm.trans (by rw [hh,map_zero]))
  exact ⟨i,ha,span_nonzero_mem ht.symm hnv (short_mono _ _ _ hg (hf.short hv))⟩

theorem noncentral_pair (g : SupportedB a b W z s i) (g' : SupportedB a b W z s j)
    (he : group a W i ≠ group a W j)
    (hd : δ ∈ multiplierSpace a c W (nextKernel x) s) (hne : δ ≠ 0) :
    ¬fitImage a c W (nextKernel x) s δ ≤ Submodule.span F {z} := by
  intro hl
  obtain ⟨_,hk,hz⟩ := h.central_group hd hne hl
  exact he ((h.center_alone hk hz g).symm.trans (h.center_alone hk hz g'))

theorem three_no_C (ht : 3 ≤ matchDim a b W (prevKernel z) s) :
    matchDim a c W (nextKernel x) s = 0 := by
  by_contra! hn
  obtain ⟨δ,hd,hne⟩ := exists_nonzero_of_dim (Nat.pos_of_ne_zero hn)
  obtain ⟨l,r₀,e⟩ := h.B_basis ht
  apply h.noncentral_pair (e.supported 0) (e.supported 1) (e.apart (by decide)) hd hne
  apply e.basis.fitImage_le h.Cker
  intro i
  obtain ⟨v,hv,hf⟩ := fit_exists hd (e.basis.mem i)
  obtain ⟨j,k,hij,hik,hjk⟩ := three_away i
  exact ⟨v,h.two_rows h.thirteen (e.supported j) (e.supported k) (e.apart hjk)
    hd (e.basis.mem i) (e.basis.off hij.symm) (e.basis.off hik.symm) hv hf,hf⟩

theorem double_matches (hs : s.card = 13) :
    matchDim a b W (prevKernel z) s = 2 ∧ matchDim a c W (nextKernel x) s = 2 := by
  have := h.total
  have := h.Bmax
  have := h.C_two h.thirteen
  have := h.three_no_C
  omega

end FourCut

end
end OctonionRank.RankTwenty
