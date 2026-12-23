module

public import OctonionRank.RankTwenty.LineNeighbors

@[expose] public section

namespace OctonionRank.RankTwenty
noncomputable section

variable {L : Finset LabelSet} {I U G H K : LabelSet} {i j : Labels} {D : Labels → LabelSet}


structure PlaneSystem (I : LabelSet) (L : Finset LabelSet) (U : LabelSet)
    (D : Labels → LabelSet) : Prop extends LineSystem I L U where
  rows : ∀ i ∈ U, D i ⊆ I
  own : ∀ i ∈ U, i ∈ D i
  lower : ∀ i ∈ U, 7 ≤ (D i).card
  upper : ∀ i ∈ U, (D i).card ≤ 8
  lines : ∀ i ∈ U, ∀ G ∈ L, (G ∩ D i).card ≤ 1
  one_way : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → i ∈ D j → j ∉ D i
  pair : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → (D i ∩ D j).card ≤ 4
  arrow : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → i ∈ D j →
    (D i ∩ D j).card + 5 ≤ (D i).card

def incoming (U : LabelSet) (D : Labels → LabelSet) (i : Labels) :=
  U.filter fun j => i ∈ D j

theorem mem_incoming : j ∈ incoming U D i ↔ j ∈ U ∧ i ∈ D j := Finset.mem_filter

theorem incoming_total (U : LabelSet) (D : Labels → LabelSet) :
    ∑ i ∈ U, (incoming U D i).card = ∑ i ∈ U, (D i ∩ U).card := by
  unfold incoming
  simp_rw [← sum_test]
  rw [Finset.sum_comm]
  simp_rw [sum_mem]


namespace PlaneSystem
variable (e : PlaneSystem I L U D)
include e


theorem hit (hi : i ∈ U) : i ∈ incoming U D i := mem_incoming.mpr ⟨hi,e.own _ hi⟩

theorem row_size (hi : i ∈ U) : (D i).card ≤ (D i ∩ U).card + L.card := by
  have hs : D i \ U ⊆ L.biUnion (fun G => G ∩ D i) := by
    intro j hj
    obtain ⟨hj,hne⟩ := Finset.mem_sdiff.mp hj
    by_contra h
    apply hne
    exact (e.uncovered j).mpr ⟨e.rows _ hi hj,fun G hg hk =>
      h (Finset.mem_biUnion.mpr ⟨G,hg,Finset.mem_inter.mpr ⟨hk,hj⟩⟩)⟩
  have := card_union_bound _ hs (e.lines _ hi)
  have := Finset.card_sdiff_add_card_inter (D i) U
  omega

theorem local_size (hi : i ∈ U) : (incoming U D i).card + (D i ∩ U).card ≤ U.card + 1 := by
  have hh : incoming U D i ∩ (D i ∩ U) ⊆ {i} := by
    intro j hj
    obtain ⟨hk,hj⟩ := Finset.mem_inter.mp hj
    obtain ⟨hj',he⟩ := mem_incoming.mp hk
    apply Finset.mem_singleton.mpr
    by_contra hn
    exact e.one_way i hi j hj' (Ne.symm hn) he (Finset.mem_inter.mp hj).1
  rw [← Finset.card_union_add_card_inter]
  exact Nat.add_le_add (Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset _ _) Finset.inter_subset_right))
    ((Finset.card_le_card hh).trans (Finset.card_singleton _).le)

theorem balance : 14 ≤ U.card + 1 + 2 * L.card := by
  have hl := Finset.sum_le_sum (s := U) (fun i hi => (e.lower _ hi).trans (e.row_size hi))
  have hr := Finset.sum_le_sum (s := U) (fun _ hi => e.local_size hi)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul] at hl
  rw [Finset.sum_add_distrib,incoming_total,Finset.sum_const,smul_eq_mul] at hr
  apply Nat.le_of_mul_le_mul_left _ (Finset.card_pos.mpr e.nonempty)
  rw [Nat.mul_add,← Nat.mul_assoc,show U.card * 2 * L.card = 2 * (U.card * L.card) by ring]
  omega

theorem alternatives :
    (L.card = 0 ∧ U.card = 15) ∨ (L.card = 1 ∧ U.card = 11) := by
  have := e.balance
  have := e.incidence
  have := e.seven
  have := Finset.card_pos.mpr e.nonempty
  rcases L.eq_empty_or_nonempty with hl|hl
  · have := Finset.card_eq_zero.mpr hl
    have := Finset.card_le_card e.inside
    have := e.fifteen
    omega
  have := Finset.card_pos.mpr hl
  obtain ⟨d,hd,he⟩ := e.double_bound hl
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases this with h|h|h|h|h <;> rw [h] at he <;> omega


end PlaneSystem

end
end OctonionRank.RankTwenty
