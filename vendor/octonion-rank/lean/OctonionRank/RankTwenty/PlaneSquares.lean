module

public import OctonionRank.RankTwenty.PlaneSystem

@[expose] public section

namespace OctonionRank.RankTwenty
noncomputable section

variable {L : Finset LabelSet} {I U G H K : LabelSet} {i j : Labels} {D : Labels → LabelSet}


theorem sum_inter (D : Labels → LabelSet) (U : LabelSet) :
    (∑ i ∈ U, ∑ j ∈ U, (D i ∩ D j ∩ U).card) =
      ∑ k ∈ U, (incoming U D k).card * (incoming U D k).card := by
  let a := fun k i => if k ∈ D i then 1 else 0
  have hh (i j : Labels) : (D i ∩ D j ∩ U).card = ∑ k ∈ U, a k i * a k j := by
    rw [← sum_mem]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∈ D i <;> simp [a,h]
  have h₁ (i : Labels) : (∑ j ∈ U, ∑ k ∈ U, a k i * a k j) =
      ∑ k ∈ U, a k i * (∑ j ∈ U, a k j) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp_rw [hh,h₁]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul]
  have ht : ∑ i ∈ U, a k i = (incoming U D k).card := sum_test _ _
  rw [ht]

def discount (D : Labels → LabelSet) (i j : Labels) : ℕ :=
  if i ∈ D j then 9 - (D i).card else 0

theorem total_discount (D : Labels → LabelSet) (U : LabelSet) :
    (∑ i ∈ U, ∑ j ∈ U, discount D i j) =
      ∑ i ∈ U, (incoming U D i).card * (9 - (D i).card) := by
  apply Finset.sum_congr rfl
  intro i _
  unfold discount incoming
  rw [← Finset.sum_filter]
  simp

theorem plane_inequality (k d : ℕ) (hl : 7 ≤ d) (hu : d ≤ 8) :
    16*k + 76 ≤ k*k + k*(9-d) + k*(9-d) + 16*d := by
  have h₁ (x : ℕ) : 2*x*k ≤ k*k + x*x := by
    by_cases hh : x ≤ k
    · have := Nat.mul_le_mul_left (k-x) hh
      rw [Nat.sub_mul,Nat.sub_mul] at this
      have h₁ := Nat.mul_le_mul_right x hh
      have h₂ := Nat.mul_le_mul_right k hh
      rw [Nat.mul_comm x k] at this h₂
      rw [Nat.mul_assoc,Nat.mul_comm x k]
      omega
    have := Nat.mul_le_mul_left (x-k) (le_of_not_ge hh)
    rw [Nat.sub_mul,Nat.sub_mul] at this
    have h₁ := Nat.mul_le_mul_right k (le_of_not_ge hh)
    have h₂ := Nat.mul_le_mul_right x (le_of_not_ge hh)
    rw [Nat.mul_comm k x] at this h₂
    rw [Nat.mul_assoc]
    omega
  rcases (show d = 7 ∨ d = 8 by omega) with rfl|rfl
  · have := h₁ 6
    omega
  have := h₁ 7
  omega


end
end OctonionRank.RankTwenty
