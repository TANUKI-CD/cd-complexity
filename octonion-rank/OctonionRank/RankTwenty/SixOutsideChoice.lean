module

public import OctonionRank.RankTwenty.SixOutsideRows

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {k l : Labels} {t p q : Vec 8 F}

variable {L : Fin 3 → Labels} {r : Fin 3 → Vec 8 F} {m n o : Fin 3}


/-- A basis with two of its supported rows through the common point. -/
structure OneOutside (a b : Factors F) (W : Space F) (z y : Vec 8 F) (s : LabelSet)
    (L : Fin 3 → Labels) (r : Fin 3 → Vec 8 F) (m n o : Fin 3) : Prop where
  three : BThree a b W z s L r
  mn : m ≠ n
  mo : m ≠ o
  no : n ≠ o
  left : a (L m) y = 0
  right : a (L n) y = 0
  out : a (L o) y ≠ 0

abbrev BackPair (c b : Factors F) (Z : Space F) (y z : Vec 8 F)
    (s : LabelSet) (i j : Labels) :=
  TwoOutside (pull c conjEquiv) (pull b conjEquiv) (conjugateSpace Z) (conjEquiv y)
    (conjEquiv z) s i j

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (f : NullFlag Z y x)
include f


theorem outside_choice :
    (∃ i j, TwoOutside a b W z y s i j) ∨
    ∃ L r m n o, OneOutside a b W z y s L r m n o := by
  by_cases he : ∃ i j, TwoOutside a b W z y s i j
  · exact Or.inl he
  right
  rcases h.match_options with ⟨hb,_⟩|⟨_,hc⟩
  · obtain ⟨L,r,e⟩ := h.B_three hb.ge
    obtain ⟨o,ho⟩ : ∃ o, a (L o) y ≠ 0 := by
      by_contra! hz
      exact f.first.1 (e.basis.total _ (h.y_mem f) hz)
    obtain ⟨m,n,hom,hon,hmn⟩ := three_away o
    have hh (k) (hk : o ≠ k) : a (L k) y = 0 := by
      by_contra hn
      exact he ⟨_,_,e.supported o,e.supported k,e.basis.separate hk,ho,hn⟩
    exact ⟨_,_,_,_,_,e,hmn,hom.symm,hon.symm,hh _ hom,hh _ hon,ho⟩
  obtain ⟨i,j,g,g',hd,hi,hj⟩ := h.outside_pair f hc.ge
  exact (he ⟨i,j,g,g',hd,hi,hj⟩).elim

theorem no_both_pairs (g : TwoOutside a b W z y s i j) (d : BackPair c b Z y z s k l) :
    False := by
  obtain ⟨q,hq,hn,hsub,hk⟩ := h.outside_second f g
  have hu := h.back f
  have hk' := hk _ (BackCut.transfer hu d.first) (by
    simpa only [pull_apply,conj_twice] using d.left)
  have hl' := hk _ (BackCut.transfer hu d.second) (by
    simpa only [pull_apply,conj_twice] using d.right)
  have hs := hu.outside_secant h.flag.dual_flag d (conjugate_mem.mpr hq)
    (conjEquiv.map_ne_zero_iff.mpr hn) (by rwa [pull_apply,conj_twice])
    (by rwa [pull_apply,conj_twice])
  rw [supp_pull,conj_twice] at hs
  have hh := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint d.sep,hu.outside_triple h.flag.dual_flag d,
    hu.outside_triple h.flag.dual_flag d.swap] at hh
  have hl := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint g.sep,h.outside_triple f g,h.outside_triple f g.swap] at hl
  have := Finset.card_sdiff_add_card_eq_card ((supp_subset (a := c) hq).trans h.Z_full.le)
  have := h.thirteen
  omega


end SixCut

end
end OctonionRank.RankTwenty
