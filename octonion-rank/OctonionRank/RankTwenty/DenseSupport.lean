module

public import OctonionRank.RankTwenty.Four

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


theorem Law.dense_ranks (h : Law a b c) (hm : Floor a b c 10) (hx : Point x) :
    localRank b (supp a x) = 8 ∧ localRank c (supp a x) = 8 := by
  have hn : 19 < (supp a x).card + 10 := by have := hm.first x hx; omega
  exact ⟨hm.second.rank_on_many ((next_singular hx.1).restrict
      (fun _ hy => mem_next.mpr (h.kerB hy))) hn,
    hm.third.rank_on_many ((prev_singular hx.1).restrict
      (fun _ hz => mem_prev.mpr (h.kerC hz))) hn⟩

theorem Law.dense_weight (h : Law a b c) (hm : Floor a b c 10) : Lower a 12 := by
  intro x hx
  have := h.dense_ranks hm hx
  have := (h.null_ranks hx.1 hx.2).2.2
  omega

theorem Law.ten_twelve (h : Law a b c) (hm : Floor a b c 10) : Floor a b c 12 :=
  ⟨h.dense_weight hm, h.rot.dense_weight hm.rot, h.rot.rot.dense_weight hm.rot.rot⟩

theorem no_ten : ¬ AtMinimum F 10 := by
  rintro ⟨a,b,c,h,hm,x,hx,he⟩
  have := h.dense_weight hm x hx
  omega

theorem no_eleven : ¬ AtMinimum F 11 := by
  rintro ⟨a,b,c,h,hm,x,hx,he⟩
  have := h.dense_weight (hm.weaken (by decide)) x hx
  omega

theorem Law.twelve [IsAlgClosed F] (h : Law a b c) (h₂ : (2 : F) ≠ 0) :
    Floor a b c 12 := h.ten_twelve (h.dense h₂)

theorem rank_twenty_of_dense_exclusion (h₂ : (2 : F) ≠ 0)
    (h : (2 : AlgebraicClosure F) ≠ 0 →
      ∀ a b c : Factors (AlgebraicClosure F), Law a b c → Floor a b c 12 → False) :
    20 ≤ tensorRank (zornTensor : Tensor 8 8 8 F) :=
  rank_twenty_of_exclusion h₂ fun h' a b c hl => h h' a b c hl (hl.twelve h')

end
end OctonionRank.RankTwenty
