module

public import OctonionRank.RankTwenty.RouteColumns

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

theorem expand_shift {A D : Cols F} {n : Three}
    (he : ∀ j, A j = onRows t s (D (j+n))) (v : Vec 3 F) :
    expandCols A (shuffle F n v) = onRows t s (expandCols D v) := by
  rw [expand_sum,expand_sum,map_sum]
  simp only [shuffle_apply,he,map_smul]
  exact Equiv.sum_comp (Equiv.addRight n) (fun i => v i • onRows t s (D i))

theorem Switch.cofactor (h : Switch t s) {A D : Cols F} {n : Three}
    (he : ∀ j, A j = onRows t s (D (j+n))) (v : Vec 3 F) :
    cof A (onRows t s v) = shuffle F n (cof D v) := by
  funext i
  rw [shuffle_apply,cof_apply,cof_apply,he,he,h.bracket,add_right_comm i 1,add_right_comm i 2]

def colWt (i : Three) := colDegrees (x+z) i + offset I₄
theorem offset_eq : offset I₄ = -dc := by
  rw [offset,dc,place,place,show ((0:D),0) = (0:T) from rfl,map_zero,
    ← map_neg,Prod.neg_mk,neg_zero]

theorem wt₀ : colWt 0 = dp-dc := by rw [colWt,offset_eq,sub_eq_add_neg]; rfl
theorem wt₁ : colWt 1 = db-dc := by rw [colWt,offset_eq,sub_eq_add_neg]; rfl
theorem wt₂ : colWt 2 = dc-dc := by rw [colWt,offset_eq,sub_eq_add_neg]; rfl

structure RowShift (K : GD →+ GD) (d v : GD) (n : Three) : Prop where
  even : ∀ i, K (colWt (i+n)) = colWt i + v
  odd : d+d+K (offset I₄)-offset I₄ = v

theorem ahead_shift : RowShift ahead da de 2 := by
  constructor
  · intro i
    fin_cases i
    · change ahead (colWt 2) = colWt 0 + de
      rw [wt₂,wt₀,sub_self,map_zero,de]; abel
    · change ahead (colWt 0) = colWt 1 + de
      rw [wt₀,wt₁,map_sub,ahead_dp,ahead_dc,nextX,da,de]; abel
    change ahead (colWt 1) = colWt 2 + de
    rw [wt₁,wt₂,map_sub,ahead_db,ahead_dc,de]; abel
  rw [offset_eq,map_neg,ahead_dc,de]
  abel

theorem behind_shift : RowShift behind de (dc-db) 1 := by
  constructor
  · intro i
    fin_cases i
    · change behind (colWt 1) = colWt 0 + (dc-db)
      rw [wt₁,wt₀,map_sub,behind_db,behind_dc]; abel
    · change behind (colWt 2) = colWt 1 + (dc-db)
      rw [wt₂,wt₁,sub_self,map_zero]; abel
    change behind (colWt 0) = colWt 2 + (dc-db)
    rw [wt₀,wt₂,map_sub,behind_dp,behind_dc,nextX,de]; abel
  rw [offset_eq,map_neg,behind_dc]
  abel

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
