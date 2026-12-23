module

public import OctonionRank.RankTwenty.SwitchWeights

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

theorem ahead_base (g : G) : ahead (revIncl g) = incl (rotation g) := by
  simpa only [expand_dst,zero_smul,add_zero] using ahead_level g 0
theorem behind_base (g : G) : behind (incl g) = revIncl (rotation.symm g) := by
  simpa only [expand_src,zero_smul,add_zero] using behind_level g 0

theorem ahead_db : ahead db = dc+da+da := by
  simpa only [expand_dst,map_zero,one_smul,zero_add] using ahead_level 0 1
theorem behind_dc : behind dc = db+de+de := by
  simpa only [expand_src,map_zero,one_smul,zero_add] using behind_level 0 1

theorem ahead_dp : ahead dp = nextX dp da := by
  rw [← rev_det,ahead_base,rot_det,nextX,map_add,map_add,map_add,incl_det,incl_active,rev_det]
  rfl
theorem behind_dp : behind dp = nextX dp de := by
  rw [← incl_det,behind_base,rotates.symm.det_grade,nextX,map_add,map_add,map_add,
    rev_det,rev_active,incl_det]
  rfl

theorem ahead_dc : ahead dc = dp+da+da := by
  rw [← rev_fiber,ahead_base,rot_fiber,map_add,map_add,incl_det,incl_active]
theorem behind_db : behind db = dp+de+de := by
  rw [← incl_fiber,behind_base,rotates.symm.fiber_grade,rotates.symm.det_grade]
  simp only [nextX,map_add,map_neg,rev_det,rev_active]
  abel

theorem ahead_de : ahead de = -da := by
  rw [← rev_active,ahead_base,rot_active,map_neg,incl_active]
theorem behind_da : behind da = -de := by
  rw [← incl_active,behind_base,rotates.symm.act,map_neg,rev_active]

theorem ahead_period : ahead (period (x+z)) = period (x+z) := by
  rw [period_eq,map_sub,map_add,ahead_db,ahead_dc,ahead_dp,nextX,da]
  abel
theorem behind_period : behind (period (x+z)) = period (x+z) := by
  rw [period_eq,map_sub,map_add,behind_db,behind_dc,behind_dp,nextX,de]
  abel

theorem ahead_grade (b : ℤ) (g : G) :
    ahead (levelDst b g) - 19 • de = levelSrc b (rotation g) := by
  rw [ahead_level,level_src,de,sub_smul]
  simp only [smul_sub,smul_add]
  abel

theorem behind_grade (b : ℤ) (g : G) :
    behind (levelSrc b g) - 19 • (dc-db) = levelDst b (rotation.symm g) := by
  have h := ahead_grade b (rotation.symm g)
  rw [rotation.apply_symm_apply] at h
  rw [← h]
  -- rewrite the base grade before applying the inverse action
  rw [ahead_level,map_sub,map_nsmul,map_add,behind_base,map_zsmul,map_add,map_add,
    behind_dc,behind_da,expand_dst,rotation.symm_apply_apply]
  rw [de,map_sub,behind_dc,behind_dp,nextX,de]
  simp only [smul_add,smul_sub,smul_neg]
  abel

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
