module

public import OctonionRank.RankTwenty.RouteProjection

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone Board
namespace Tower

open CyclicTest
variable {a b c : Factors F}
variable {t s r : Node F}

theorem outward_visible (h₂ : (2:F) ≠ 0) (hl : Law a b c) (y : src F) (i : NIndex F) :
    Reg (boardSrc F) y (ahead ((boardDst a b c).deg (secondIndex F i)))
      ((boardDst a b c).coord (secondIndex F i) ∘ outward h₂ hl) := by
  have ht := dst_projection a b c
  rw [ht.degree,ht.coord,ahead_base]
  have hh := forward_chart h₂ hl (centerAt (sourceMap F) y) i
  exact (src_projection F).reg hh

theorem inward_visible (h₂ : (2:F) ≠ 0) (hl : Law a b c) (y : dst a b c) (i : NIndex F) :
    Reg (boardDst a b c) y (behind ((boardSrc F).deg (.inl i)))
      ((boardSrc F).coord (.inl i) ∘ inward h₂ hl) := by
  have ht := src_projection F
  rw [ht.degree,ht.coord,behind_base]
  have hh := backward_chart h₂ hl (centerAt (targetMap a b c) y) i
  exact (dst_projection a b c).reg hh

theorem src_extra (y : src F) : RegV (boardSrc F) y dc (extra (sourceMap F)) := by
  have he := second_regular (E := Maps F) (flags F) (mapBasis F) (placeSrc F y)
  exact he.along (φ := placeSrc F)

theorem dst_extra (y : dst a b c) : RegV (boardDst a b c) y db (extra (targetMap a b c)) := by
  have he := first_regular (E := Maps F) (flags F) (mapBasis F) (placeDst a b c y)
  exact he.along (φ := placeDst a b c)

theorem outward_regular (h₂ : (2:F) ≠ 0) (hl : Law a b c) (y : src F) :
    RegularAt (boardDst a b c) (boardSrc F) (outward h₂ hl) ahead y := by
  rintro ((i|i)|i)
  · exact outward_visible h₂ hl y (.inl i)
  · change Reg _ _ (ahead db) _
    rw [ahead_db]
    have hh := (travel_forward h₂ hl).send (src_extra y) (extra_mem _)
    exact hh ((mapBasis F).coord i)
  exact outward_visible h₂ hl y (.inr i)

theorem inward_regular (h₂ : (2:F) ≠ 0) (hl : Law a b c) (y : dst a b c) :
    RegularAt (boardSrc F) (boardDst a b c) (inward h₂ hl) behind y := by
  rintro (i|i)
  · exact inward_visible h₂ hl y i
  have he : (boardSrc F).deg (.inr i) = dc := by
    change fiberDeg (More I₄) = dc
    rw [dc,place,show ((0:D),0) = (0 : T) from rfl,map_zero]
    rfl
  rw [he,behind_dc]
  have hh := (travel_reverse h₂ hl).send (dst_extra y) (extra_mem _)
  exact hh ((mapBasis F).coord i)

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
