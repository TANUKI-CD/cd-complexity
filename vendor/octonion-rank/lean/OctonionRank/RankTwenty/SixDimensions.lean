module

public import OctonionRank.RankTwenty.SixDoubleC

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem pair_zero_first (hw : finrank F W = 3) (a : Factors F) (i j : Labels) :
    ∃ w ∈ W, w ≠ 0 ∧ a i w = 0 ∧ a j w = 0 := by
  obtain ⟨U,hu,hd,hi⟩ := cut_space (d := 2) W hw.ge (a i)
  obtain ⟨V,hv,hd',hj⟩ := cut_space (d := 1) U hd.ge (a j)
  obtain ⟨w,hw,hn⟩ := exists_nonzero_of_dim (W := V) (by omega)
  exact ⟨w,hu (hv hw),hn,hi _ (hv hw),hj _ hw⟩

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem double_no_B_three (g : DoubleC a c W Z x s i j v u)
    (ht : 3 ≤ matchDim a b W (prevKernel z) s) : False := by
  obtain ⟨l,r,e⟩ := h.B_three ht
  obtain ⟨w,hw,hn,hi,hj⟩ := pair_zero_first h.flag.dim a i j
  exact hn (e.basis.total _ hw (fun k => h.double_contains_B g (e.supported k) hw hi hj))

theorem B_three_C_one (ht : 3 ≤ matchDim a b W (prevKernel z) s) :
    matchDim a c W (nextKernel x) s ≤ 1 := by
  by_contra! hc
  obtain ⟨l,r,e⟩ := h.B_three ht
  rw [← h.active] at hc
  obtain ⟨p⟩ := pick_on (show 2 ≤ matchDim a c W (nextKernel x) (used a W) from hc)
  rw [h.active] at p
  obtain ⟨_,_,g⟩ := h.double_of_pivots p (h.C_two_small e p)
  exact h.double_no_B_three g ht

theorem match_options :
    (matchDim a b W (prevKernel z) s = 3 ∧ matchDim a c W (nextKernel x) s = 1) ∨
    (matchDim a b W (prevKernel z) s = 2 ∧ matchDim a c W (nextKernel x) s = 2) := by
  have := h.Bmax
  have := h.four_matches
  have := h.C_at_most_two
  have := h.B_three_C_one
  omega

theorem match_sum :
    matchDim a b W (prevKernel z) s + matchDim a c W (nextKernel x) s = 4 := by
  have := h.match_options
  omega

end SixCut

end
end OctonionRank.RankTwenty
