module

public import OctonionRank.RankTwenty.SharedConic

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem conj_match {d : I → F} (hd : d ∈ multiplierSpace a b (cutBy a I) (cutBy b I) I) :
    d ∈ multiplierSpace (pull a conjEquiv) (pull b conjEquiv)
      (cutBy (pull a conjEquiv) I) (cutBy (pull b conjEquiv) I) I := by
  apply fits_choose
  intro w hw
  rw [cutBy_mem,supp_pull,← cutBy_mem] at hw
  obtain ⟨u,hu,hf⟩ := fit_exists hd hw
  refine ⟨conjEquiv u,?_,fun i => ?_⟩
  · rwa [cutBy_mem,supp_pull,conj_twice,← cutBy_mem]
  · rw [pull_apply,conj_twice,pull_apply,hf i]

theorem Six.no_shared [Infinite F] (h : Six a b c x I) (hz : Six b c a z I) : False := by
  have h₁ : Shared a b c x z I (cutBy a I) (cutBy b I) (cutBy c I) := ⟨h,hz,rfl,rfl,rfl⟩
  rcases h₁.either_match with hb|hc
  · obtain ⟨d,hd,hn⟩ := exists_nonzero_of_dim hb
    exact h₁.no_iso hd hn
  obtain ⟨d,hd,hn⟩ := exists_nonzero_of_dim hc
  have h₂ : Shared (pull a conjEquiv) (pull c conjEquiv) (pull b conjEquiv)
      (conjEquiv z) (conjEquiv x) I (cutBy (pull a conjEquiv) I)
      (cutBy (pull c conjEquiv) I) (cutBy (pull b conjEquiv) I) :=
    ⟨hz.reverse,h.reverse,rfl,rfl,rfl⟩
  exact h₂.no_iso (conj_match hd) hn

theorem Law.no_shared_six [Infinite F] (h : Law a b c) (h₂ : (2 : F) ≠ 0)
    (hm : Floor a b c 6) (hx : Point x) (hy : Point y)
    (hs : (supp a x).card = 6) (he : supp a x = supp b y) : False := by
  let J := (supp a x)ᶜ
  have hJ : J.card = 13 := by have := card19 (supp a x); unfold J; omega
  have hx' : Six c a b x J := ⟨h.rot.rot,h₂,hm.rot.rot,hx,(compl_compl _).symm,hJ⟩
  exact hx'.no_shared (show Six a b c y J from
    ⟨h,h₂,hm,hy,he.symm.trans (compl_compl _).symm,hJ⟩)

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem C_eight : localRank c s = 8 := by
  have hn : localRank c s ≠ 7 := by
    intro he
    have hh := (h.flag.rankC h.six.law h.active.le).2.mp he
    rw [h.full] at hh
    exact h.six.no_shared (h.six.of_silent h.flag.last hh)
  have := h.Crank
  have := localRank_le8 c s
  omega

theorem C_four : projDim c (nextKernel x) s = 4 := by
  have := h.Cdim
  have := h.C_eight
  omega

theorem C_ker : (evaluate c s).ker = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  have := localRank_add8 c s
  have := h.C_eight
  omega

theorem four_matches : 4 ≤ matchDim a b W (prevKernel z) s +
    matchDim a c W (nextKernel x) s := by
  have hh := h.lower
  rw [h.C_eight,show s.card = 13 by rw [h.full,h.six.card]] at hh
  omega

end SixCut

end
end OctonionRank.RankTwenty
