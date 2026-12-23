module

public import OctonionRank.RankTwenty.TowerRotation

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


def normalize : T ≃+ G where
  toFun := Board.plus (x+z)
  invFun d := let a := (enlarge I₄).symm d; (a.1+a.2 • (x+z),a.2)
  left_inv := by
    rintro ⟨d,n⟩
    simp [Board.plus]
  right_inv := by
    intro g
    simp [Board.plus]
  map_add' := map_add _

theorem norm_base (g : D) : normalize (g,0) = baseLine g := plus_base _ _
theorem norm_wt : normalize (0,1) = activeD := plus_one _

def rotateIndex : T →+ T :=
  normalize.symm.toAddMonoidHom.comp
    (rotation.toAddMonoidHom.comp ((enlarge I₄).toAddMonoidHom.comp (Edge.reverse D)))

theorem rot_norm (g : D) (n : ℤ) :
    normalize (rotateIndex (g,n)) = rotation (enlarge I₄ (g,-n)) :=
  normalize.apply_symm_apply _

theorem rot_base (g : D) :
    normalize (rotateIndex (g,0)) = rotation (baseLine g) := by
  rw [rot_norm,neg_zero]; rfl

theorem rot_wt : normalize (rotateIndex (0,1)) = -(baseDet + activeD + activeD) := by
  rw [rot_norm,show ((0:D),(-1:ℤ)) = -(0,1) by simp,map_neg,map_neg]
  exact congrArg Neg.neg rot_fiber

theorem moves : Moves rotateIndex (x,0) (z,0) (u,0) (v,0) (w,0) (0,1) := by
  constructor <;> apply normalize.injective
  · rw [rot_base,norm_base,rot_x]
  · simp only [rot_base,nextX,map_add,norm_base,norm_wt,rot_z]
  · rw [rot_wt,nextD,map_sub,map_sub,map_sub,map_neg,norm_wt,norm_base,norm_base,baseDet,map_add]
    abel
  · rw [rot_base,map_add,norm_base,norm_wt,rot_u]
  · rw [rot_base,map_add,norm_base,norm_wt,rot_v]
  rw [rot_base,map_add,norm_base,norm_wt,rot_w]

def moveVector : L := (-25,-28,-22)

def translation : T := include3 (x,0) (z,0) (0,1) moveVector

theorem translation_eq :
    normalize translation = -25 • baseLine x + -28 • baseLine z + -22 • activeD := by
  simp only [translation,moveVector,include3,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    map_add,map_zsmul,norm_base,norm_wt]

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
