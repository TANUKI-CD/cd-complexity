module

public import OctonionRank.RankTwenty.FourShift

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


theorem relations_nine (hs : s.card = 14) :
    finrank F (productRelations a (prevKernel x) W s) ≤ 9 := by
  let P := prevKernel x
  let R := productRelations a P W s
  let B := weighted (1 : s → F)
  let T := B.orthogonal R
  have hl (w) (hw : w ∈ W) :
      (scaleRows (restricted a P s) (weights a w s)).range ≤ T := by
    rintro _ ⟨p,rfl⟩
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun _ hf => hf w hw p)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have ha := h.active.ge hi
  obtain ⟨w,hw,hk⟩ := generic_input a (W ⊓ (evaluate a (group a W i)).ker)
  rw [used_group_cut ha,h.active] at hk
  have h₁ : lanes s (weights a w s) = s \ group a W i := by
    rw [← hk]
    ext j
    rw [mem_lanes,mem_supp]
    exact ⟨fun ⟨_,hn⟩ => hn,fun hn => ⟨h.active.le (supp_subset hw.1 (mem_supp.mpr hn)),hn⟩⟩
  let U := (scaleRows (restricted a P s) (weights a w s)).range
  have hu : finrank F U = 4 := by
    unfold U
    rw [← lanes_rank,h₁]
    apply h.four.A_large (Finset.sdiff_subset.trans h.sub)
    have := h.group_bound ha
    have := Finset.card_sdiff_add_card_eq_card ((group_sub _ _ i).trans h.active.le)
    omega
  have ht : U < T := by
    refine lt_of_le_of_ne (hl w hw.1) ?_
    intro he
    obtain ⟨v,hv,hn⟩ := mem_used.mp ha
    let p : P := ⟨v,h.flag.left hv⟩
    have hm := hl _ hv (mem_range_self (scaleRows (restricted a P s) (weights a v s)) p)
    obtain ⟨q,hq⟩ := he.ge hm
    have hh : a i w * a i q = a i v * a i v := congrFun hq ⟨i,hi⟩
    rw [mem_evaluate_ker.mp hw.2 i (group_self ha),zero_mul] at hh
    exact mul_ne_zero hn hn hh.symm
  have hh := Submodule.finrank_lt_finrank_of_lt ht
  unfold T B at hh
  rw [LinearMap.BilinForm.finrank_orthogonal (weighted_nd (fun _ => one_ne_zero)),
    finrank_fintype_fun_eq_card,Fintype.card_coe] at hh
  change finrank F R ≤ 9
  omega

theorem C_one (hs : s.card = 14) : matchDim a c W (nextKernel x) s ≤ 1 := by
  by_contra! ht
  obtain ⟨δ,ε,e⟩ := h.full_pencil hs ht
  have := (h.relations_ten hs e).trans (h.relations_nine hs)
  omega

theorem B_positive (hs : s.card = 14) : 1 ≤ matchDim a b W (prevKernel z) s := by
  have := h.total
  have := h.C_one hs
  omega

end FourCut

end
end OctonionRank.RankTwenty
