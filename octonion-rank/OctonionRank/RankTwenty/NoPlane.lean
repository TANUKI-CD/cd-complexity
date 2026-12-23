module

public import OctonionRank.RankTwenty.PlanePivot

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


namespace SilentFour
variable {k : ℕ} (r : SilentFour a b c x I) (hi : I.card = 13)
include r hi

theorem short_four_false (hd : 4 ≤ finrank F (shortened c (nextKernel x) I G))
    (hb : projDim b (tangent x) G ≤ 4) : False := by
  have he := Submodule.eq_of_le_of_finrank_le (short_le c (nextKernel x) I G)
    ((next_dim r.base).le.trans hd)
  have hh := used_shortened c (nextKernel x) I G
  rw [he] at hh
  have := r.H_five hi.ge hh
  omega

variable [Infinite F] (h2 : (2 : F) ≠ 0) (g : GeneralCut a b x z)
include h2 g

theorem no_plane (p : CPivots a c x z I 3) (i : Fin 3)
    (ht : projDim a (prevKernel x) (lanes I (p.d i)) = 2) : False := by
  obtain ⟨j,l,hji,hli,hlj⟩ := (show ∀ i : Fin 3, ∃ j l : Fin 3,
    j ≠ i ∧ l ≠ i ∧ l ≠ j by decide) i
  let A := lanes I (p.d i)
  let B := lanes I (p.d j)
  let C := lanes I (p.d l)
  let Q := nextKernel x
  have ha := r.pivot_plane g p le_rfl i
  have hb := r.pivot_plane g p le_rfl j
  have hc := r.pivot_plane g p le_rfl l
  have h₁ : finrank F (shortened c Q I A) = 2 := ha.dim.trans ht
  have h₂ : finrank F (shortened c Q I A) + 1 ≤ finrank F (shortened c Q I (B ∪ A)) :=
    p.add_lane (p.p_notin hji)
  have h₃ : finrank F (shortened c Q I (B ∪ A)) + 1 ≤
      finrank F (shortened c Q I (C ∪ (B ∪ A))) :=
    p.add_lane fun h => (Finset.mem_union.mp h).elim (p.p_notin hlj) (p.p_notin hli)
  have h₄ : projDim b (tangent x) A ≤ 2 :=
    (r.H_plane h2 hi (short_le _ _ _ _) ha).trans ht.le
  have h₅ : projDim b (tangent x) (B ∪ A) ≤ projDim b (tangent x) A + 1 :=
    r.H_step h2 hi (short_le _ _ _ _) hb.live (r.pivot_outside g p hli hlj ht)
  have hsub : C \ (B ∪ A) ⊆ C \ A :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_right
  have h₆ : projDim b (tangent x) (C ∪ (B ∪ A)) ≤ projDim b (tangent x) (B ∪ A) + 1 :=
    r.H_step h2 hi (short_le _ _ _ _) hc.live
      ((projDim_sub a _ hsub).trans (r.pivot_outside g p hji hlj.symm ht))
  have hd : 4 ≤ finrank F (shortened c Q I (C ∪ (B ∪ A))) := by omega
  exact r.short_four_false hi hd (by omega)

theorem pivot_one (p : CPivots a c x z I k) (hk : 3 ≤ k) (i : Fin k) :
    projDim a (prevKernel x) (lanes I (p.d i)) ≤ 1 := by
  have hh := p.first_dim i
  change projDim a _ _ + k ≤ projDim c _ _ + 1 at hh
  rw [r.C_dim,g.rank] at hh
  by_contra! hlt
  have he : k = 3 := by omega
  subst k
  exact r.no_plane hi h2 g p i (by omega)

theorem pivot_H_one (p : CPivots a c x z I k) (hk : 3 ≤ k) (i : Fin k) :
    projDim b (tangent x) (lanes I (p.d i)) ≤ 1 :=
  (r.H_plane h2 hi (short_le _ _ _ _) (r.pivot_plane g p hk i)).trans (r.pivot_one hi h2 g p hk i)

theorem lanes_H_bound (p : CPivots a c x z I k) (hk : 3 ≤ k) (J : Finset (Fin k)) :
    projDim b (tangent x) (J.biUnion (fun i => lanes I (p.d i))) ≤ J.card := by
  apply (projDim_biUnion b _ J _).trans
  exact (Finset.sum_le_sum (s := J) (fun i _ => r.pivot_H_one hi h2 g p hk i)).trans_eq (by simp)

theorem lanes_H_all (p : CPivots a c x z I k) (hk : 3 ≤ k) :
    projDim b (tangent x) p.allLanes ≤ k := by
  have hh := r.lanes_H_bound hi h2 g p hk Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hh
  exact hh

theorem cutC_three : matchDim a c (sectionAt x z) (nextKernel x) I ≤ 3 := by
  by_contra! hn
  obtain ⟨p⟩ := r.picks g (show 4 ≤ matchDim a c _ _ _ from hn)
  exact r.short_four_false hi p.allLanes_rank (r.lanes_H_all hi h2 g p (by decide))

end SilentFour

end
end OctonionRank.RankTwenty
