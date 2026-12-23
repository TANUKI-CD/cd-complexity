module

public import OctonionRank.RankTwenty.LineSystem

@[expose] public section

namespace OctonionRank.RankTwenty
noncomputable section

variable {L : Finset LabelSet} {I U G H K : LabelSet} {i j : Labels} {D : Labels → LabelSet}


def neighbors (L : Finset LabelSet) (G : LabelSet) :=
  L.filter fun H => G ≠ H ∧ (G ∩ H).Nonempty

theorem mem_neighbors : H ∈ neighbors L G ↔ H ∈ L ∧ G ≠ H ∧ (G ∩ H).Nonempty :=
  Finset.mem_filter

theorem card_union_bound {n : ℕ} (f : LabelSet → LabelSet)
    (hs : H ⊆ L.biUnion f) (hd : ∀ G ∈ L, (f G).card ≤ n) : H.card ≤ L.card * n := by
  refine ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans ?_
  simpa only [Finset.sum_const,smul_eq_mul] using
    (Finset.sum_le_sum (s := L) (g := fun _ => n) hd)


namespace LineSystem
variable (e : LineSystem I L U)
include e


theorem neighbor_count (hg : G ∈ L) :
    (G ∩ doubles I L).card ≤ (neighbors L G).card := by
  have hl : G ∩ doubles I L ⊆ (neighbors L G).biUnion (fun H => G ∩ H) := by
    intro i hi
    obtain ⟨hi,hi'⟩ := Finset.mem_inter.mp hi
    obtain ⟨_,H,hH,K,hK,hne⟩ := mem_doubles.mp hi'
    have hh : ∃ H ∈ through L i, G ≠ H := by
      by_cases he : G = H
      · exact ⟨K,hK,he ▸ hne⟩
      exact ⟨H,hH,he⟩
    obtain ⟨H,hH,h₁⟩ := hh
    obtain ⟨hH,h₂⟩ := mem_through.mp hH
    have hm := Finset.mem_inter.mpr ⟨hi,h₂⟩
    exact Finset.mem_biUnion.mpr ⟨H,mem_neighbors.mpr ⟨hH,h₁,i,hm⟩,hm⟩
  simpa only [mul_one] using (card_union_bound (n := 1) _ hl fun H hH =>
    e.meet _ hg _ (mem_neighbors.mp hH).1 (mem_neighbors.mp hH).2.1)

theorem nonneighbor_cover (hg : G ∈ L) :
    doubles I L ⊆ (L \ neighbors L G).biUnion (fun H => H ∩ doubles I L) := by
  intro i hi
  obtain ⟨_,H,hH,K,hK,hne⟩ := mem_doubles.mp hi
  obtain ⟨hH,hiH⟩ := mem_through.mp hH
  obtain ⟨hK,hiK⟩ := mem_through.mp hK
  by_cases h₁ : H ∈ neighbors L G
  · have h₂ : K ∉ neighbors L G := by
      intro hh
      obtain ⟨_,h₃,h₄⟩ := mem_neighbors.mp h₁
      obtain ⟨_,h₅,h₆⟩ := mem_neighbors.mp hh
      exact Finset.disjoint_left.mp (e.triangle _ hg _ hH _ hK h₃ h₅ hne h₄ h₆) hiH hiK
    exact Finset.mem_biUnion.mpr ⟨K,Finset.mem_sdiff.mpr ⟨hK,h₂⟩,Finset.mem_inter.mpr ⟨hiK,hi⟩⟩
  exact Finset.mem_biUnion.mpr ⟨H,Finset.mem_sdiff.mpr ⟨hH,h₁⟩,Finset.mem_inter.mpr ⟨hiH,hi⟩⟩

theorem double_bound (hl : L.Nonempty) :
    ∃ d : ℕ, d ≤ 4 ∧ (doubles I L).card ≤ (L.card - d) * d := by
  obtain ⟨G,hg,hh⟩ := Finset.exists_max_image L (fun G => (G ∩ doubles I L).card) hl
  refine ⟨(G ∩ doubles I L).card,(Finset.card_le_card Finset.inter_subset_left).trans (e.size G hg).le,?_⟩
  have hb := card_union_bound _ (e.nonneighbor_cover hg) (fun H hH => hh H (Finset.mem_sdiff.mp hH).1)
  rw [Finset.card_sdiff_of_subset (show neighbors L G ⊆ L from Finset.filter_subset _ _)] at hb
  exact hb.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (e.neighbor_count hg) _))


end LineSystem

end
end OctonionRank.RankTwenty
