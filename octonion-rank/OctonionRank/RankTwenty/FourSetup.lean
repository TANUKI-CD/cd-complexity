module

public import OctonionRank.RankTwenty.Five

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


/-- A point on four labels with the remaining fifteen indexed by I. -/
structure Four (a b c : Factors F) (x : Vec 8 F) (I : LabelSet) : Prop where
  law : Law a b c
  two : (2 : F) ≠ 0
  base : Point x
  off : supp b x = Iᶜ
  card : I.card = 15

theorem Law.four_of_weight (h : Law a b c) (h₂ : (2 : F) ≠ 0) (hx : Point x)
    (hn : (supp b x).card = 4) : Four a b c x (supp b x)ᶜ :=
  ⟨h,h₂,hx,(compl_compl _).symm,by have := card19 (supp b x); omega⟩

namespace Four
variable (h : Four a b c x I)
include h


theorem weight : (supp b x).card = 4 := by
  rw [h.off]
  have := card19 I
  have := h.card
  omega

theorem reverse : Four (pull c conjEquiv) (pull b conjEquiv) (pull a conjEquiv)
    (conjEquiv x) I :=
  ⟨h.law.rot.rot.rev,h.two,h.base.conj,by rw [supp_pull,conj_twice,h.off],h.card⟩

theorem silent : x ∈ (evaluate b I).ker := by
  rw [← supp_disjoint,h.off]
  exact disjoint_compl_left

theorem kerA : (evaluate a (supp b x)).ker = prevKernel x := by
  apply h.law.prev_at_four h.base
  have := h.law.rot.null_ranks h.base.1 h.base.2
  have := h.weight
  omega

theorem kerC : (evaluate c (supp b x)).ker = nextKernel x := by
  apply h.law.next_at_four h.base
  have := h.law.rot.null_ranks h.base.1 h.base.2
  have := h.weight
  omega

theorem Adef : cutBy a I = prevKernel x := by rw [cutBy,← h.off,h.kerA]
theorem Cdef : cutBy c I = nextKernel x := by rw [cutBy,← h.off,h.kerC]

theorem A_supp (hw : w ∈ prevKernel x) : supp a w ⊆ I :=
  cutBy_mem.mp (h.Adef.ge hw)

theorem C_supp (hv : v ∈ nextKernel x) : supp c v ⊆ I :=
  cutBy_mem.mp (h.Cdef.ge hv)

theorem A_sub : used a (prevKernel x) ⊆ I := by rw [← h.Adef]; exact cutBy_used _ _
theorem C_sub : used c (nextKernel x) ⊆ I := by rw [← h.Cdef]; exact cutBy_used _ _

variable [IsAlgClosed F]

theorem A_full : used a (prevKernel x) = I :=
  Finset.eq_of_subset_of_card_le h.A_sub
    (h.card.le.trans (h.law.silent_fifteen h.two h.base (ker_mono b h.A_sub h.silent)))

theorem C_full : used c (nextKernel x) = I :=
  Finset.eq_of_subset_of_card_le h.C_sub
    (h.card.le.trans (h.law.silent_fifteen_C h.two h.base (ker_mono b h.C_sub h.silent)))

theorem whole : SilentFour a b c x I :=
  ⟨h.law,h.base,h.A_full,h.silent⟩

theorem inner (f : NullFlag W x z) (hs : used a W = s) : InnerCut a b c x z I s W :=
  ⟨h.whole,h.two,f,hs⟩

end Four

end
end OctonionRank.RankTwenty
