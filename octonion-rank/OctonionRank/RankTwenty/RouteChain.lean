module

public import OctonionRank.RankTwenty.RouteNineteen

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

open TwoStep
variable {h₂ : (2:F) ≠ 0} {hl : Law a b c}

abbrev goMap (h₂ : (2:F) ≠ 0) (hl : Law a b c) (y : src F) := onRoof (goRow h₂ hl y)
abbrev backMap (h₂ : (2:F) ≠ 0) (hl : Law a b c) (y : dst a b c) := onRoof (backRow h₂ hl y)

theorem go_back (h₂ : (2:F) ≠ 0) (hl : Law a b c) (y : src F) :
    (goMap h₂ hl y).Cancels (backMap h₂ hl (outward h₂ hl y)) := by
  apply cancel_roof
  rw [goRow,backRow,inward_outward h₂ hl y]
  exact ((travel_forward h₂ hl).switches y).cancel_change rfl

theorem back_go (h₂ : (2:F) ≠ 0) (hl : Law a b c) (y : dst a b c) :
    (backMap h₂ hl y).Cancels (goMap h₂ hl (inward h₂ hl y)) := by
  apply cancel_roof
  rw [goRow,backRow,outward_inward h₂ hl y]
  exact ((travel_reverse h₂ hl).switches y).cancel_change rfl

theorem go_moves (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    TwoStep.Moves (outward h₂ hl) ahead (19 • de) (goMap h₂ hl)
      ((diagram19 a b c).induce (placeDst a b c)) ((diagram19 c a b).induce (placeSrc F)) := by
  rw [positive_nineteen h₂,negative_nineteen h₂]
  exact move_nineteen (fun y => (outward_regular h₂ hl y).tendsto) ahead_period (row_forward h₂ hl)

theorem back_moves (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    TwoStep.Moves (inward h₂ hl) behind (19 • (dc-db)) (backMap h₂ hl)
      ((diagram19 c a b).induce (placeSrc F)) ((diagram19 a b c).induce (placeDst a b c)) := by
  rw [positive_nineteen h₂,negative_nineteen h₂]
  exact move_nineteen (fun y => (inward_regular h₂ hl y).tendsto) behind_period (row_reverse h₂ hl)

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
