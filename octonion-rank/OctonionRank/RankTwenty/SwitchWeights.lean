module

public import OctonionRank.RankTwenty.SwitchLayout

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

abbrev GD := Grid I₄
abbrev incl : G →+ GD := baseDeg (More I₄)
def revIncl : G →+ GD := (reflectDegree I₄).toAddMonoidHom.comp incl
def dp : GD := place (x+z) 0 0
def db : GD := place 0 1 0
def dc : GD := place 0 0 1
def da := db-dp
def de := dc-dp

theorem incl_place (g : D) (b : ℤ) : incl (enlarge I₄ (g,b)) = place g b 0 := rfl
theorem rev_place (g : D) (b : ℤ) : revIncl (enlarge I₄ (g,b)) = place g 0 b :=
  reflect_place _ _ _
theorem incl_base (g : D) : incl (baseLine g) = place g 0 0 := rfl
theorem rev_base (g : D) : revIncl (baseLine g) = place g 0 0 := rev_place g 0
theorem incl_det : incl baseDet = dp := rfl
theorem rev_det : revIncl baseDet = dp := rev_base _
theorem incl_fiber : incl fiber = db := rfl
theorem rev_fiber : revIncl fiber = dc := rev_place _ _
theorem incl_active : incl activeD = da := by rw [activeD_eq,map_sub,incl_det,incl_fiber]; rfl
theorem rev_active : revIncl activeD = de := by rw [activeD_eq,map_sub,rev_det,rev_fiber]; rfl
theorem period_eq : period (x+z) = db+dc-dp := by
  simp only [period,db,dc,dp,place_add,place_sub,zero_add,add_zero,sub_zero,zero_sub]

theorem expand_src (g : G) (d : ℤ) : enlarge (More I₄) (g,d) = incl g + d • dc := by
  rw [grow_deg]
  have he : fiberDeg (More I₄) = dc := by
    rw [dc,place,show ((0:D),0) = (0 : T) from rfl,map_zero]
    rfl
  rw [he]

theorem expand_dst (g : G) (d : ℤ) : levelDst d g = revIncl g + d • db := by
  rw [levelDst,expand_src,map_add,map_zsmul,show reflectDegree I₄ dc = db from reflect_place _ _ _]
  rfl

theorem level_src (g : G) (d : ℤ) :
    levelSrc d g = incl g + d • (da+da) + 19 • dp + (d-19) • dc := by
  rw [levelSrc,expand_src,rawShift,sub_neg_eq_add,map_add,map_add,map_zsmul,map_nsmul,
    incl_det,map_add,incl_active,← add_assoc]

def stacked (K : G ≃+ G) (j : G →+ GD) (t : GD) : GD →+ GD where
  toFun x := j (K ((enlarge _).symm x).1) + ((enlarge _).symm x).2 • t
  map_zero' := by simp
  map_add' x y := by simp only [map_add,Prod.fst_add,Prod.snd_add,add_smul]; abel

def ahead : GD →+ GD :=
  (stacked rotation incl (dc+da+da)).comp (reflectDegree I₄).toAddMonoidHom
def behind : GD →+ GD := stacked rotation.symm revIncl (db+de+de)

theorem reflect_twice (d : GD) : reflectDegree I₄ (reflectDegree I₄ d) = d :=
  (reflectDegree I₄).symm_apply_apply _

theorem ahead_level (g : G) (b : ℤ) : ahead (levelDst b g) =
    incl (rotation g) + b • (dc+da+da) := by
  change incl (rotation ((enlarge _).symm (reflectDegree I₄ (reflectDegree I₄ _))).1) + _ = _
  simp only [AddEquiv.coe_toAddMonoidHom,levelDst,reflect_twice,AddEquiv.symm_apply_apply]

theorem behind_level (g : G) (c : ℤ) : behind (enlarge _ (g,c)) =
    revIncl (rotation.symm g) + c • (db+de+de) := by
  simp only [behind,stacked,AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddEquiv.symm_apply_apply]

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
