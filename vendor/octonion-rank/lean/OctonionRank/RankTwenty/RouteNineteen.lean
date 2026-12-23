module

public import OctonionRank.RankTwenty.RouteRow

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

def positiveRow (a b c : Factors F) (i : Labels) :=
  oneMatrix (boardSrc F) (nodeAt (sourceMap F))
    (fun y => colsForward (nodeAt (sourceMap F) y) (extra (sourceMap F) y) a b c i)

def negativeRow (a b c : Factors F) (i : Labels) :=
  oneMatrix (boardDst a b c) (nodeAt (targetMap a b c))
    (fun y => colsBackward (nodeAt (targetMap a b c) y) (extra (targetMap a b c) y) a b c i)

def goRow (h₂ : (2:F) ≠ 0) (hl : Law a b c) (y : src F) :=
  rowChange 2 (nodeAt (sourceMap F) y) (nodeAt (targetMap a b c) (outward h₂ hl y))

def backRow (h₂ : (2:F) ≠ 0) (hl : Law a b c) (y : dst a b c) :=
  rowChange 1 (nodeAt (targetMap a b c) y) (nodeAt (sourceMap F) (inward h₂ hl y))

theorem row_forward (h₂ : (2:F) ≠ 0) (hl : Law a b c) (i : Labels) :
    TwoStep.Moves (outward h₂ hl) ahead de (goRow h₂ hl)
      (negativeRow a b c i) (positiveRow a b c i) := by
  unfold goRow negativeRow positiveRow
  apply (travel_forward h₂ hl).matrix (outward_regular h₂ hl) ahead_shift
  intro y
  exact ((travel_forward h₂ hl).switches y).columns (extra _ y) a b c i

theorem row_reverse (h₂ : (2:F) ≠ 0) (hl : Law a b c) (i : Labels) :
    TwoStep.Moves (inward h₂ hl) behind (dc-db) (backRow h₂ hl)
      (positiveRow a b c i) (negativeRow a b c i) := by
  unfold backRow negativeRow positiveRow
  apply (travel_reverse h₂ hl).matrix (inward_regular h₂ hl) behind_shift
  intro y
  exact ((travel_reverse h₂ hl).switches y).columns_rev _ (extra_mem _ y) a b c i

set_option maxHeartbeats 50000 in
theorem frame_bundle (h₂ : (2:F) ≠ 0) :
    Bundled (E := Row F) (BaseBoard F) (allMaps F (frame ∘ ground)) := by
  have hh := ((oriented F).all_family (E := F) (flag_closed h₂)).bundled
  have ht := (projection (E := Maps F) (flags F) (mapBasis F)).bundled (E := Row F) hh
  exact ht

open TwoStep

theorem positive_nineteen (h₂ : (2:F) ≠ 0) (a b c : Factors F) :
    (diagram19 c a b).induce (placeSrc F) = nineteen (positiveRow a b c) (period (x+z)) := by
  have ht := induce_complex (frame_bundle h₂) (placeSrc F) firstVec secondVec c a b
    (colDegrees (x+z)) (offset I₄) (period (x+z))
  exact ht

theorem negative_nineteen (h₂ : (2:F) ≠ 0) (a b c : Factors F) :
    (diagram19 a b c).induce (placeDst a b c) = nineteen (negativeRow a b c) (period (x+z)) := by
  have ht := induce_complex (frame_bundle h₂) (placeDst a b c) firstVec secondVec a b c
    (colDegrees (x+z)) (offset I₄) (period (x+z))
  exact ht

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
