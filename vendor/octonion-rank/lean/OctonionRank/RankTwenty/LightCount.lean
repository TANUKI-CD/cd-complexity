module

public import OctonionRank.RankTwenty.LightRelation

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

variable {τ : Type*} [Fintype τ] {f : τ → Vec 8 F} {D₀ : ℕ}
open Classical

namespace LightFamily
variable (l : LightFamily a b x I f D₀)
include l


theorem weight_sum :
    ∑ i ∈ I, (hits a f i).card ≤ Fintype.card τ * 5 := by
  simp only [hits,Finset.card_filter]
  rw [Finset.sum_comm]
  have ht (k : τ) : ∑ i ∈ I, (if a i (f k) ≠ 0 then 1 else 0 : ℕ) ≤ 5 := by
    rw [← Finset.card_filter]
    exact (Finset.card_le_card (show I.filter (fun i => a i (f k) ≠ 0) ⊆ supp a (f k)
      from fun _ hi => mem_supp.mpr (Finset.mem_filter.mp hi).2)).trans (l.few k)
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => ht k)

theorem impossible [Infinite F] (h : SilentFour a b c x I) (h₂ : (2 : F) ≠ 0)
    (hc : I.card = 14) (hd : 0 < D₀) : False := by
  have hm := h.tangent_many h₂ hc
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (tangentLabels b x I).card)
  have he : D₀ = 2 := by
    have := l.no_three h hi
    by_contra hn
    exact l.no_one h (by omega) hi
  have hu := l.weight_sum
  have hh : 4 < Fintype.card τ := by
    let H := tangentLabels b x I
    have hHI : H ⊆ I := Finset.inter_subset_right
    have hl : I.card + H.card ≤ ∑ i ∈ I, (hits a f i).card := by
      have hsum (j) (hj : j ∈ I) :
          (1 : ℕ) + (if j ∈ H then 1 else 0) ≤ (hits a f j).card := by
        by_cases h' : j ∈ H
        · rw [ite_eq_left h',l.degree j h',he]
        simpa [h'] using l.visible h he hj
      have hh := Finset.sum_le_sum hsum
      rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,← Finset.card_filter] at hh
      have hs : I.filter (fun j => j ∈ H) = H := by
        ext j
        rw [Finset.mem_filter]
        exact and_iff_right_of_imp (fun hj => hHI hj)
      rwa [hs] at hh
    change 9 ≤ H.card at hm
    omega
  obtain ⟨h₅,u₀,h₀,hn⟩ := l.few_roots he h.base hh
  have hl := Finset.sum_le_sum (s := I)
    (fun _ hi => l.relation_two he h₀ hn (l.visible h he hi))
  rw [Finset.sum_const,smul_eq_mul,hc] at hl
  omega

end LightFamily

end
end OctonionRank.RankTwenty
