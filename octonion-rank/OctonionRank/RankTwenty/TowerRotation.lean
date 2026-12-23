module

public import OctonionRank.RankTwenty.TowerDegrees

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


def baseDet := baseLine (x+z)
def activeD := mapDeg (x+z)

theorem activeD_eq : activeD = fiber - baseDet := rfl

def turnFive : G →+ G :=
  five (baseLine z) (nextX (baseLine x) activeD) (baseLine u + activeD)
    (baseLine v + activeD) (baseDet + activeD + activeD)

def backFive : G →+ G :=
  five (nextX (baseLine z) activeD) (baseLine x) (baseLine u + activeD)
    (baseLine v + activeD) (baseDet + activeD + activeD)

theorem turnFive_active : turnFive activeD = -activeD := by
  rw [activeD_eq,turnFive,map_sub,five_fiber,baseDet,five_base]
  simp only [map_add,four_x,four_z,activeD_eq,baseDet,nextX]
  abel

theorem backFive_active : backFive activeD = -activeD := by
  rw [activeD_eq,backFive,map_sub,five_fiber,baseDet,five_base]
  simp only [map_add,four_x,four_z,activeD_eq,baseDet,nextX]
  abel

theorem turn_back : turnFive.comp backFive = AddMonoidHom.id G := by
  apply five_ext <;>
    simp only [AddMonoidHom.comp_apply,AddMonoidHom.id_apply,backFive,five_base,five_fiber,
      four_x,four_z,four_u,four_v,nextX,map_add,turnFive_active] <;>
    simp only [turnFive,baseDet,map_add,five_base,four_x,four_z,four_u,four_v,nextX,activeD_eq] <;> abel

theorem back_turn : backFive.comp turnFive = AddMonoidHom.id G := by
  apply five_ext <;>
    simp only [AddMonoidHom.comp_apply,AddMonoidHom.id_apply,turnFive,five_base,five_fiber,
      four_x,four_z,four_u,four_v,nextX,map_add,backFive_active] <;>
    simp only [backFive,baseDet,map_add,five_base,four_x,four_z,four_u,four_v,nextX,activeD_eq] <;> abel

def rotation : G ≃+ G where
  toFun := turnFive
  invFun := backFive
  left_inv := fun a => DFunLike.congr_fun back_turn a
  right_inv := fun a => DFunLike.congr_fun turn_back a
  map_add' := map_add turnFive

theorem rot_x : rotation (baseLine x) = baseLine z := (five_base _ _ _ _ _ _).trans (four_x _ _ _ _)
theorem rot_z : rotation (baseLine z) = nextX (baseLine x) activeD :=
  (five_base _ _ _ _ _ _).trans (four_z _ _ _ _)
theorem rot_u : rotation (baseLine u) = baseLine u + activeD :=
  (five_base _ _ _ _ _ _).trans (four_u _ _ _ _)
theorem rot_v : rotation (baseLine v) = baseLine v + activeD :=
  (five_base _ _ _ _ _ _).trans (four_v _ _ _ _)
theorem rot_fiber : rotation fiber = baseDet+activeD+activeD := five_fiber _ _ _ _ _
theorem rot_active : rotation activeD = -activeD := turnFive_active

theorem rot_det : rotation baseDet = nextX baseDet activeD := by
  simp only [baseDet,map_add,rot_x,rot_z,nextX]
  abel

theorem rot_w : rotation (baseLine w) = baseLine w+activeD := by
  simp only [w,map_add,map_sub,rot_x,rot_z,rot_u,rot_v,nextX]
  abel

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
