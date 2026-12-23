module

public import OctonionRank.RankTwenty.GeneralExchange

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem GeneralCut.row_rank (g : GeneralCut a b x q) (hi : i ∈ used a (prevKernel x))
    (G : LabelSet) : projDim a (cutRow a (sectionAt x q) i) G =
      min (projDim a (cutRow a (prevKernel x) i) G) 2 := by
  have hh := g.rank (insert i G)
  rw [projDim_insert hi,projDim_insert (g.full.ge hi)] at hh
  omega

theorem GeneralCut.row_used (g : GeneralCut a b x q) (hi : i ∈ used a (prevKernel x)) :
    used a (cutRow a (sectionAt x q) i) = used a (prevKernel x) \ group a (prevKernel x) i := by
  have he := used_group_cut hi
  rw [group_ker_eq hi] at he
  rw [← he]
  ext j
  have hh := g.row_rank hi {j}
  have h₁ (Y : Space F) : j ∈ used a Y ↔ 0 < projDim a Y {j} := by simp [projDim_pos]
  rw [h₁,h₁]
  change _ ↔ 0 < projDim a (cutRow a (prevKernel x) i) {j}
  omega

theorem restrict_cut_match (hd : d ∈ multiplierSpace a b W P I) (hi : i ∈ I) :
    d ∈ multiplierSpace a b (cutRow a W i) (cutRow b P i) I := by
  apply fits_choose
  intro w hw
  obtain ⟨v,hv,hf⟩ := fit_exists hd hw.1
  have hz : a i w = 0 := hw.2
  exact ⟨v,⟨hv,mem_ker.mpr (by rw [fits_iff.mp hf i hi,hz,mul_zero])⟩,hf⟩

theorem match_on_subspace (hd : d ∈ multiplierSpace a b W P I) (hh : Y ≤ W) :
    d ∈ multiplierSpace a b Y P I := fits_choose fun _ hw => fit_exists hd (hh hw)

theorem match_active_at (hd : d ∈ multiplierSpace a b W P I) (hi : i ∈ lanes I d)
    (ha : i ∈ used a W) : i ∈ used b P := by
  obtain ⟨w,hw,hn⟩ := mem_used.mp ha
  obtain ⟨v,hv,hf⟩ := fit_exists hd hw
  obtain ⟨hs,he⟩ := mem_lanes.mp hi
  exact mem_used.mpr ⟨v,hv,by rw [fits_iff.mp hf i hs]; exact mul_ne_zero he hn⟩

theorem match_complement (hd : d ∈ multiplierSpace a b W P I) {e : I → F}
    (he : e ∈ multiplierSpace a b W P I) (hr : 0 < projDim a W (lanes I e)) :
    projDim a W (lanes I d \ lanes I e) < finrank F P := by
  obtain ⟨i,hi,ha⟩ := projDim_pos.mp hr
  obtain ⟨w,hw,hn⟩ := mem_used.mp ha
  obtain ⟨v,hv,hf⟩ := fit_exists he hw
  obtain ⟨hs,hni⟩ := mem_lanes.mp hi
  have hn' : v ≠ 0 := by
    intro hh
    exact mul_ne_zero hni hn ((fits_iff.mp hf i hs).symm.trans (by rw [hh,map_zero]))
  let D := lanes I d \ lanes I e
  have hh : v ∈ (evaluate b D).ker :=
    short_kernel (Finset.sdiff_subset.trans (lanes_sub _ _)) Finset.sdiff_disjoint (hf.short hv)
  have := dim_pos_mem (show v ∈ P ⊓ (evaluate b D).ker from ⟨hv,hh⟩) hn'
  have := projDim_add b P D
  exact (subrank_match hd Finset.sdiff_subset).trans_lt
    (show projDim b P D < finrank F P by omega)

theorem glue_match {e : I → F} (hd : d ∈ multiplierSpace a b W Y I)
    (he : e ∈ multiplierSpace a b Z Y I) (hp : W ⊔ Z = P)
    (hg : G ⊆ lanes I d) (hu : t ≠ 0)
    (hm : ∀ j : I, (j : Labels) ∈ G → e j = t * d j) :
    projDim a P G ≤ finrank F Y := by
  let k : G → I := fun i => ⟨i,lanes_sub _ _ (hg i.property)⟩
  let m := fun j => d (k j)
  have hn : G ⊆ lanes G m := by
    intro i hi
    exact mem_lanes.mpr ⟨hi,(lanes_mem (i := k ⟨i,hi⟩)).mp (hg hi)⟩
  have hl : m ∈ multiplierSpace a b P Y G := by
    apply fits_choose
    intro w hw
    obtain ⟨v,hv,u,hu',rfl⟩ := Submodule.mem_sup.mp (hp.ge hw)
    obtain ⟨r,hr,hf⟩ := fit_exists hd hv
    obtain ⟨s,hs,hf'⟩ := fit_exists he hu'
    refine ⟨r + t⁻¹ • s,Y.add_mem hr (Y.smul_mem _ hs),fun i => ?_⟩
    change b (k i) _ = d (k i) * a (k i) _
    rw [map_add,map_smul,smul_eq_mul,hf (k i),hf' (k i),hm (k i) i.property,map_add,
      mul_add,mul_assoc,inv_mul_cancel_left₀ hu]
  exact (subrank_match hl hn).trans (projDim_le_dim _ _ _)

end
end OctonionRank.RankTwenty
