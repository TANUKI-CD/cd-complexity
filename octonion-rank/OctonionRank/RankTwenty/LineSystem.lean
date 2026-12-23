module

public import OctonionRank.RankTwenty.PairedTriangle

@[expose] public section

namespace OctonionRank.RankTwenty
noncomputable section

variable {L : Finset LabelSet} {I U G H K : LabelSet} {i j : Labels} {D : Labels → LabelSet}


/-- Incidence conditions on the paired lines and the uncovered labels. -/
structure LineSystem (I : LabelSet) (L : Finset LabelSet) (U : LabelSet) : Prop where
  fifteen : I.card = 15
  sub : ∀ G ∈ L, G ⊆ I
  size : ∀ G ∈ L, G.card = 4
  meet : ∀ G ∈ L, ∀ H ∈ L, G ≠ H → (G ∩ H).card ≤ 1
  triangle : ∀ G ∈ L, ∀ H ∈ L, ∀ K ∈ L, G ≠ H → G ≠ K → H ≠ K →
    (G ∩ H).Nonempty → (G ∩ K).Nonempty → Disjoint H K
  uncovered : ∀ i, i ∈ U ↔ i ∈ I ∧ ∀ G ∈ L, i ∉ G
  nonempty : U.Nonempty

def through (L : Finset LabelSet) (i : Labels) := L.filter (fun G => i ∈ G)
def doubles (I : LabelSet) (L : Finset LabelSet) :=
  I.filter (fun i => 1 < (through L i).card)

theorem mem_through : G ∈ through L i ↔ G ∈ L ∧ i ∈ G := Finset.mem_filter

theorem mem_doubles : i ∈ doubles I L ↔
    i ∈ I ∧ ∃ G ∈ through L i, ∃ H ∈ through L i, G ≠ H := by
  rw [doubles,Finset.mem_filter,Finset.one_lt_card]

theorem sum_test {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∑ x ∈ s, if p x then 1 else 0) = (s.filter p).card := by
  simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) p s)

theorem sum_mem (G I : LabelSet) :
    (∑ i ∈ I, if i ∈ G then 1 else 0) = (G ∩ I).card := by
  rw [sum_test,Finset.filter_mem_eq_inter,Finset.inter_comm]

namespace LineSystem
variable (e : LineSystem I L U)
include e


theorem inside : U ⊆ I := fun _ hi => ((e.uncovered _).mp hi).1

theorem two (i : Labels) : (through L i).card ≤ 2 := by
  by_contra! hn
  obtain ⟨G,hg,H,hh,K,hk,h₁,h₂,h₃⟩ := Finset.two_lt_card.mp hn
  obtain ⟨hg,hi⟩ := mem_through.mp hg
  obtain ⟨hh,hj⟩ := mem_through.mp hh
  obtain ⟨hk,hl⟩ := mem_through.mp hk
  exact Finset.disjoint_left.mp (e.triangle G hg H hh K hk h₁ h₂ h₃
    ⟨_,Finset.mem_inter.mpr ⟨hi,hj⟩⟩ ⟨_,Finset.mem_inter.mpr ⟨hi,hl⟩⟩) hj hl

theorem degree (hi : i ∈ I) :
    (through L i).card + (if i ∈ U then 1 else 0) = 1 + (if i ∈ doubles I L then 1 else 0) := by
  have h₁ : i ∈ U ↔ (through L i).card = 0 := by
    rw [e.uncovered,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    simp [hi,mem_through]
  have h₂ : i ∈ doubles I L ↔ 1 < (through L i).card := by simp [doubles,hi]
  have := e.two i
  simp only [h₁,h₂]
  split_ifs <;> omega

theorem incidence :
    L.card * 4 + U.card = 15 + (doubles I L).card := by
  have h₁ : ∑ i ∈ I, (through L i).card = L.card * 4 := by
    unfold through
    simp_rw [← sum_test]
    rw [Finset.sum_comm]
    simp_rw [sum_mem]
    rw [Finset.sum_congr rfl (g := fun _ => 4) (fun G hg => by
      rw [Finset.inter_eq_left.mpr (e.sub _ hg),e.size G hg])]
    simp
  have h₂ := Finset.sum_congr (s₁ := I) rfl fun i hi => e.degree hi
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,h₁,sum_mem,sum_mem,
    Finset.inter_eq_left.mpr e.inside,Finset.inter_eq_left.mpr
      (show doubles I L ⊆ I from Finset.filter_subset _ _)] at h₂
  simpa [e.fifteen] using h₂

theorem seven : L.card ≤ 7 := by
  have := Finset.card_le_card (show doubles I L ⊆ I from Finset.filter_subset _ _)
  have := e.incidence
  have := e.fifteen
  omega


end LineSystem

end
end OctonionRank.RankTwenty
