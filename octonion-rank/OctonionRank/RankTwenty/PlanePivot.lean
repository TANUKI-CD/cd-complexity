module

public import OctonionRank.RankTwenty.FourHLower

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


variable {U : Space F} {k : ℕ}

theorem projDim_biUnion {ι : Type*} (a : Factors F) (W : Space F) (s : Finset ι)
    (f : ι → LabelSet) :
    projDim a W (s.biUnion f) ≤ ∑ i ∈ s, projDim a W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty,Finset.sum_empty]
    exact (projDim_zero.mpr (by simp)).le
  | insert i t hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi]
    exact (projDim_union_le _ _ _ _).trans (Nat.add_le_add_left ih _)

namespace PivotFamily
variable (p : PivotsOn a c W U I k)

/-- Each new pivot adds a dimension to the shortened space. -/
theorem add_lane {j : Fin k} (hn : (p.p j : Labels) ∉ G) :
    finrank F (shortened c U I G) + 1 ≤
      finrank F (shortened c U I (lanes I (p.d j) ∪ G)) := by
  obtain ⟨w,hw⟩ := p.at_one j
  obtain ⟨v,hv,he⟩ := matching_short (p.mem j)
    (mem_range_self (scaleRows (restricted a W I) (p.d j)) w)
  have hnv : v ∉ shortened c U I G := by
    intro hm
    have hz : evaluate c I v (p.p j) = 0 :=
      (mem_short.mp hm).2 _ (p.p j).property hn
    rw [he,scaleRows_apply,p.at_p,hw] at hz
    simp at hz
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_of_ne (short_mono _ _ _ Finset.subset_union_right)
    fun he' => hnv (he'.ge (short_mono _ _ _ Finset.subset_union_left hv))

def allLanes : LabelSet := Finset.univ.biUnion fun i => lanes I (p.d i)

theorem allLanes_sub (i : Fin k) : lanes I (p.d i) ⊆ p.allLanes :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩

theorem allLanes_in : p.allLanes ⊆ I := by
  intro i hi
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  exact lanes_sub _ _ hj

theorem allLanes_rank : k ≤ finrank F (shortened c U I p.allLanes) := by
  have hh := p.selected_dim p.allLanes Finset.univ (fun j _ => p.allLanes_sub j)
  rw [Finset.card_univ,Fintype.card_fin] at hh
  exact hh.trans (projDim_le_dim _ _ _)

end PivotFamily

abbrev CPivots (a c : Factors F) (x z : Vec 8 F) (I : LabelSet) (k : ℕ) :=
  PivotsOn a c (sectionAt x z) (nextKernel x) I k

theorem SilentFour.picks (r : SilentFour a b c x I) (g : GeneralCut a b x z)
    (hl : k ≤ matchDim a c (sectionAt x z) (nextKernel x) I) :
    Nonempty (CPivots a c x z I k) := by
  have he := r.cut_active g
  rw [← he] at hl ⊢
  exact pick_on hl

namespace SilentFour
variable (r : SilentFour a b c x I) (g : GeneralCut a b x z)
include r g

theorem pivot_plane (p : CPivots a c x z I k) (hk : 3 ≤ k) (j : Fin k) :
    MatchPlane a c (prevKernel x) (shortened c (nextKernel x) I (lanes I (p.d j)))
      I (lanes I (p.d j)) := by
  apply r.plane g (p.mem j)
  have h := p.first_dim j
  change projDim a _ _ + k ≤ projDim c _ _ + 1 at h
  rw [r.C_dim] at h
  omega

/-- If one pivot has rank two, every other pivot contributes on
at most one new first direction. Their combined short space misses
the remaining pivot, so it has dimension at most three. -/
theorem pivot_outside (p : CPivots a c x z I 3) {i j l : Fin 3}
    (hli : l ≠ i) (hlj : l ≠ j)
    (hi : projDim a (prevKernel x) (lanes I (p.d i)) = 2) :
    projDim a (prevKernel x) (lanes I (p.d j) \ lanes I (p.d i)) ≤ 1 := by
  let G := lanes I (p.d i)
  let H := lanes I (p.d j)
  let Q := nextKernel x
  let V := shortened c Q I (H ∪ G)
  let L := shortened c Q I G
  let M := shortened c Q I H
  have hlt : finrank F V ≤ 3 := by
    have hh := p.add_lane (G := H ∪ G) (j := l) (fun h =>
      (Finset.mem_union.mp h).elim (p.p_notin hlj) (p.p_notin hli))
    have hd := Submodule.finrank_mono (short_le c (nextKernel x) I (lanes I (p.d l) ∪ (H ∪ G)))
    change finrank F V + 1 ≤ _ at hh
    rw [next_dim r.base] at hd
    omega
  have hL : finrank F L = 2 := (r.pivot_plane g p le_rfl i).dim.trans hi
  have hker : L ≤ (evaluate c (H \ G)).ker := by
    intro v hv
    exact mem_evaluate_ker.mpr fun t ht =>
      (mem_short.mp hv).2 _ (lanes_sub _ _ (Finset.mem_sdiff.mp ht).1) (Finset.mem_sdiff.mp ht).2
  have hf : M ≤ V := short_mono _ _ _ Finset.subset_union_left
  have hk : L ≤ V ⊓ (evaluate c (H \ G)).ker :=
    le_inf (short_mono _ _ _ Finset.subset_union_right) hker
  have hb := (r.pivot_plane g p le_rfl j).cmp (H \ G) Finset.sdiff_subset
  have hu := hb.trans (projDim_mono c hf _)
  have := projDim_add c V (H \ G)
  have := Submodule.finrank_mono hk
  exact hu.trans (by omega)

end SilentFour

end
end OctonionRank.RankTwenty
