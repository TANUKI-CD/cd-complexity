module

public import OctonionRank.RankTwenty.PlaneSquares

@[expose] public section

namespace OctonionRank.RankTwenty
noncomputable section

variable {L : Finset LabelSet} {I U G H K : LabelSet} {i j : Labels} {D : Labels → LabelSet}


namespace PlaneSystem
variable (e : PlaneSystem I L U D)
include e


theorem pair_budget (hi : i ∈ U) (hj : j ∈ U) :
    (D i ∩ D j ∩ U).card + discount D i j + discount D j i ≤ 4 + if i = j then 7 else 0 := by
  have hl := Finset.card_le_card (show D i ∩ D j ∩ U ⊆ D i ∩ D j from Finset.inter_subset_left)
  have := e.lower i hi
  have := e.lower j hj
  have := e.upper i hi
  have := e.upper j hj
  unfold discount
  by_cases he : i = j
  · subst j
    rw [Finset.inter_self] at hl ⊢
    simp only [ite_eq_left (e.own _ hi),ite_true]
    omega
  rw [ite_eq_right he]
  have := e.pair i hi j hj he
  by_cases h : i ∈ D j
  · rw [ite_eq_left h,ite_eq_right (e.one_way i hi j hj he h)]
    have := e.arrow i hi j hj he h
    omega
  rw [ite_eq_right h]
  split_ifs with h'
  · have hh := e.arrow j hj i hi (Ne.symm he) h'
    rw [Finset.inter_comm] at hh
    omega
  omega

theorem sum_budget :
    (∑ i ∈ U, ((incoming U D i).card * (incoming U D i).card +
      (incoming U D i).card * (9 - (D i).card) +
      (incoming U D i).card * (9 - (D i).card))) ≤ U.card * (U.card * 4 + 7) := by
  have hh := Finset.sum_le_sum (s := U) (fun i hi =>
    Finset.sum_le_sum (s := U) (fun j hj => e.pair_budget hi hj))
  have he : (∑ i ∈ U, ∑ j ∈ U, discount D j i) =
      ∑ i ∈ U, ∑ j ∈ U, discount D i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hh
  rw [sum_inter,he,total_discount] at hh
  have ht (i) (hi : i ∈ U) : ∑ j ∈ U, (if i = j then 7 else 0) = 7 := by simp [hi]
  rw [Finset.sum_congr rfl ht] at hh
  simp only [Finset.sum_const,smul_eq_mul] at hh
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Nat.mul_add]
  exact hh

theorem impossible : False := by
  have hh := Finset.sum_le_sum (s := U) (fun i hi => plane_inequality
    (incoming U D i).card (D i).card (e.lower _ hi) (e.upper _ hi))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,Finset.sum_const,smul_eq_mul,incoming_total] at hh
  have ht := Finset.sum_le_sum (s := U) (fun _ hi => e.row_size hi)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at ht
  have hb := e.sum_budget
  rcases e.alternatives with ⟨hl,hu⟩ | ⟨hl,hu⟩ <;> rw [hl,hu] at ht <;>
    rw [hu] at hb hh <;> omega


end PlaneSystem

end
end OctonionRank.RankTwenty
