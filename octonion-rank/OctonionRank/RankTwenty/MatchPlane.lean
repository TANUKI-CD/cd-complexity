module

public import OctonionRank.RankTwenty.FourMatch

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- The local image of a match on a general hyperplane when the
first rows on its support have rank at most two. The rank statement
also holds after deleting arbitrary labels in its support. -/
structure MatchPlane (a c : Factors F) (P U : Space F) (I G : LabelSet) : Prop where
  sub : G ⊆ I
  live : used c U ∩ I = G
  dim : finrank F U = projDim a P G
  small : projDim a P G ≤ 2
  cmp : ∀ J ⊆ G, projDim a P J ≤ projDim c U J

theorem SilentFour.plane (r : SilentFour a b c x I) (g : GeneralCut a b x z)
    {d : I → F} (hd : d ∈ multiplierSpace a c (sectionAt x z) (nextKernel x) I)
    (hr : projDim a (sectionAt x z) (lanes I d) ≤ 2) :
    MatchPlane a c (prevKernel x) (shortened c (nextKernel x) I (lanes I d)) I (lanes I d) := by
  have hh := match_short_rank hd
  rw [g.rank,projDim_of_ker r.kerC] at hh
  rw [g.rank] at hr
  refine ⟨lanes_sub _ _,match_live (r.cut_active g).ge hd,
    le_antisymm (r.short_Q _) (by omega),by omega,?_⟩
  intro J hs
  have := projDim_sub a (prevKernel x) hs
  have h := match_subrank hd hs
  rw [g.rank] at h
  omega

variable {U : Space F}

theorem MatchPlane.remainder (m : MatchPlane a c P U I G)
    (hv : v ∈ U) (hn : v ≠ 0) :
    projDim a P (G \ supp c v) + 1 ≤ projDim a P G := by
  have ht : v ∈ U ⊓ (evaluate c (G \ supp c v)).ker := by
    exact ⟨hv, mem_evaluate_ker.mpr fun i hi => notMem_supp.mp (Finset.mem_sdiff.mp hi).2⟩
  have := dim_pos_mem ht hn
  have := m.cmp (G \ supp c v) Finset.sdiff_subset
  have := projDim_add c U (G \ supp c v)
  have := m.dim
  omega

theorem MatchPlane.outside (m : MatchPlane a c P U I G)
    (h : projDim c U (G \ H) ≠ projDim c U I) :
    projDim a P (G \ H) ≤ 1 := by
  have := m.cmp (G \ H) Finset.sdiff_subset
  have := projDim_sub c U (show G \ H ⊆ I from Finset.sdiff_subset.trans m.sub)
  have := projDim_le_dim c U I
  have := m.dim
  have := m.small
  omega

theorem MatchPlane.drop (m : MatchPlane a c P U I G) (hd : finrank F U = 2)
    (hg : G.Nonempty) :
    ∃ v ∈ U, v ≠ 0 ∧ (G \ supp c v).Nonempty ∧ projDim a P (G \ supp c v) ≤ 1 := by
  obtain ⟨i,hi⟩ := hg
  obtain ⟨V,hv,hdv,he⟩ := cut_space (d := 1) U hd.ge (c i)
  obtain ⟨v,hm,hn⟩ := exists_nonzero_of_dim (W := V) (by omega)
  have := m.remainder (hv hm) hn
  have := m.dim
  exact ⟨v,hv hm,hn,⟨i,Finset.mem_sdiff.mpr ⟨hi,notMem_supp.mpr (he v hm)⟩⟩,by omega⟩

theorem projDim_pos_of_active (hs : s ⊆ used a W) (hn : s.Nonempty) : 0 < projDim a W s :=
  let ⟨i,hi⟩ := hn
  projDim_pos.mpr ⟨i,hi,hs hi⟩

namespace SilentFour
variable (r : SilentFour a b c x I)
include r

/-- On a support of a vector of Q inside I, the two projected
evaluations are orthogonal with nonzero diagonal weights. Rows
already annihilated by the H space can be omitted. -/
theorem H_count (hv : v ∈ nextKernel x) (hw : W ≤ tangent x)
    (hs : G ⊆ supp c v) (ht : supp c v ∩ I ⊆ G ∪ H)
    (hk : W ≤ (evaluate b H).ker) :
    projDim a (prevKernel x) G + projDim b W G ≤ G.card := by
  have hn : ∀ i, weights c v G i ≠ 0 := fun i => mem_supp.mp (hs i.property)
  rw [← Fintype.card_coe G]
  apply weighted_bound hn
  rintro _ ⟨u,hu,rfl⟩ _ ⟨w,hw',rfl⟩
  rw [← r.law.rot.rot.trim v u w G,cyc_rot,pair_vanish r.base hu hv (hw hw')]
  intro i hi
  by_cases hcv : c i v = 0
  · exact Or.inl hcv
  by_cases hau : a i u = 0
  · exact Or.inr (Or.inl hau)
  have hm := ht (Finset.mem_inter.mpr ⟨mem_supp.mpr hcv,r.H_labels hu (mem_supp.mpr hau)⟩)
  exact Or.inr (Or.inr (mem_evaluate_ker.mp (hk hw') i ((Finset.mem_union.mp hm).resolve_left hi)))

theorem H_point (hv : v ∈ nextKernel x) (he : supp c v ∩ I = G) :
    projDim a (prevKernel x) G + projDim b (tangent x) G ≤ G.card :=
  r.H_count hv le_rfl (he.ge.trans Finset.inter_subset_left) (H := ∅)
    (he.le.trans Finset.subset_union_left) (fun _ _ => mem_evaluate_ker.mpr (by simp))

variable [Infinite F]

theorem H_increment (hu : U ≤ nextKernel x) (he : used c U ∩ I = G) (H : LabelSet) :
    projDim b (tangent x) (G ∪ H) + projDim a (prevKernel x) (G \ H) ≤
      projDim b (tangent x) H + (G \ H).card := by
  obtain ⟨v,hv,hs⟩ := generic_input c U
  rw [← hs] at he
  have hl : supp c v ∩ I ⊆ G \ H ∪ H := by
    intro i hi
    by_cases h : i ∈ H
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he.le hi,h⟩)
  have hh := r.H_count (hu hv) (W := tangent x ⊓ (evaluate b H).ker) inf_le_left
    (Finset.sdiff_subset.trans (he.ge.trans Finset.inter_subset_left)) hl inf_le_right
  rw [← Finset.sdiff_union_self_eq_union,projDim_union]
  omega

end SilentFour

end
end OctonionRank.RankTwenty
