module

public import OctonionRank.RankTwenty.TowerMove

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


def rawShift (b : ℤ) := -(b • (activeD+activeD) + 19 • baseDet)

theorem rot_shift :
    rotation (baseLine (transferShift x z)) =
      6 • baseLine z + 9 • (nextX (baseLine x) activeD) := by
  simp only [transferShift,map_add,map_nsmul,rot_x,rot_z]

theorem rot_expand (g : D) (n : ℤ) :
    rotation (enlarge I₄ (g,n)) = rotation (baseLine g) + n • (baseDet+activeD+activeD) := by
  rw [grow_deg,map_add,map_zsmul]
  exact congrArg (rotation (baseLine g) + ·) (congrArg (n • ·) rot_fiber)

theorem rot_grade (g : D) (n i : ℤ) :
    rotation (enlarge I₄ (g-transferShift x z-(i+19) • (x+z),-n+i+34)) - rawShift (i+19) =
      normalize (rotateIndex (g,n) - translation + (0,i)) := by
  have hm : normalize (0,i) = i • activeD := by
    rw [show ((0:D),i) = i • ((0,1) : T) by simp, map_zsmul,norm_wt]
  rw [map_add,map_sub,rot_norm,hm,translation_eq,rot_expand,rot_expand]
  rw [map_sub,map_sub,map_zsmul,map_sub,map_sub,map_zsmul,rot_shift]
  change rotation (baseLine g) - _ - (i+19) • rotation baseDet + _ - _ = _
  rw [rot_det,rawShift]
  simp only [nextX,baseDet,map_add,add_smul,smul_add,neg_smul]
  abel

def Corresponds (R P : Edge D) := ∀ (g : D) (n i : ℤ),
  value (R.2 (i+19)) (g-transferShift x z,-n+i+34) =
    value (P.1 i) (rotateIndex (g,n) - translation + (0,i))

theorem cut_value (A : Edge D) (w : T) (l m : ℤ) :
    value (Edge.cut A.1 l m) w =
      ∑ i ∈ Finset.Ico l m, value (A.1 i) (w + (0,i)) := by
  rw [Edge.cut,value,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change value (twist _ _) _ = _
  rw [value_shift,show ((0:D),-i) = -((0,i):T) by simp,sub_neg_eq_add]

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
