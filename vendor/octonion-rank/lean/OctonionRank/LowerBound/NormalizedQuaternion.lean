module

public import OctonionRank.Core
public import OctonionRank.LowerBound.CommutingLifts

@[expose] public section

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

-- The first block is in row order, the second in column order.
def quaternionE11 (v : Vec 8 F) : Vec 8 F := ![v 0, v 1, 0, 0, v 4, v 5, 0, 0]
def quaternionE12 (v : Vec 8 F) : Vec 8 F := ![v 2, v 3, 0, 0, 0, 0, v 4, v 5]
def quaternionE21 (v : Vec 8 F) : Vec 8 F := ![0, 0, v 0, v 1, v 6, v 7, 0, 0]

def quaternionUpper : Vec 4 F →ₗ[F] Vec 8 F where
  toFun v := ![v 0, v 1, 0, 0, v 2, v 3, 0, 0]
  map_add' v w := by
    funext i
    fin_cases i <;> simp
  map_smul' k v := by
    funext i
    fin_cases i <;> simp

def quaternionLower : Vec 4 F →ₗ[F] Vec 8 F where
  toFun v := ![0, 0, v 0, v 1, 0, 0, v 2, v 3]
  map_add' v w := by
    funext i
    fin_cases i <;> simp
  map_smul' k v := by
    funext i
    fin_cases i <;> simp

/-- Lower bound on the number of labels for a normalized paired matrix-multiplication
presentation. \(B\) and \(C\) are the second and third coefficient maps. -/
theorem normalizedQuaternion_length {r : ℕ}
    (B : Vec 8 F →ₗ[F] Vec r F) (C : Vec r F →ₗ[F] Vec 8 F)
    (X Y : Vec r F →ₗ[F] Vec r F)
    (hB : Function.Injective B) (hC : Function.Surjective C) (hComm : Function.Commute X Y)
    (h11 : ∀ v, C (B v) = quaternionE11 v)
    (h12 : ∀ v, C (X (B v)) = quaternionE12 v)
    (h21 : ∀ v, C (Y (B v)) = quaternionE21 v) :
    14 ≤ r := by
  let U := LinearMap.range (quaternionUpper (F := F))
  let V := LinearMap.range (quaternionLower (F := F))
  have hDim : finrank F V = 4 := by
    have hInj : Function.Injective (quaternionLower (F := F)) := by
      intro u v h
      funext i
      fin_cases i
      · exact congrFun h 2
      · exact congrFun h 3
      · exact congrFun h 6
      · exact congrFun h 7
    change finrank F (LinearMap.range (quaternionLower (F := F))) = 4
    rw [LinearMap.finrank_range_of_inj hInj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hDis : Disjoint V U := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    funext j
    fin_cases j <;> first | rfl | exact (congrFun hw _).symm
  have hK : ∀ v ∈ V, C (B v) = 0 := by
    rintro _ ⟨v, rfl⟩
    rw [h11]
    funext i
    fin_cases i <;> rfl
  have hX : ∀ v ∈ V, C (X (B v)) ∈ U := by
    rintro _ ⟨v, rfl⟩
    rw [h12]
    exact ⟨![v 0, v 1, 0, 0], rfl⟩
  have hY : ∀ v ∈ V, C (Y (B v)) ∈ U := by
    rintro _ ⟨v, rfl⟩
    rw [h21]
    exact ⟨![0, 0, v 2, v 3], rfl⟩
  have hSpan : V ≤ (LinearMap.ker C).map (C.comp X) ⊔ (LinearMap.ker C).map (C.comp Y) := by
    rintro _ ⟨v, rfl⟩
    let vl : Vec 4 F := ![v 0, v 1, 0, 0]
    let vr : Vec 4 F := ![0, 0, v 2, v 3]
    have hl := mem_lifted_kernel_sup_of_commute B C X Y hComm
      (quaternionLower vl) (quaternionUpper vl)
      (by rw [h21]; funext i; fin_cases i <;> rfl) (by rw [h12, h11]; rfl) (by rw [h21]; rfl)
    have hr := mem_lifted_kernel_sup_of_commute B C Y X hComm.symm
      (quaternionLower vr) (quaternionUpper vr)
      (by rw [h12]; funext i; fin_cases i <;> rfl) (by rw [h21, h11]; rfl) (by rw [h12]; rfl)
    rw [sup_comm] at hr
    have hv : vl + vr = v := by
      funext j
      fin_cases j <;> simp [vl, vr]
    simpa only [← map_add, hv] using Submodule.add_mem _ hl hr
  have h := commutingLift_dimension_bound B C X Y hB hC V U hDis hK hX hY hSpan
  rw [hDim, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Fintype.card_fin] at h
  omega

end OctonionRank
