module

public import OctonionRank.RankTwenty.InnerPlane

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

variable {l : Fin 3 → Labels} {r₀ : Fin 3 → Vec 8 F}


theorem overlap_off (hu : u ∈ liftB a b W z s i)
    (hv : supp c v ⊆ I) (hk : v ∈ (evaluate c (group a W i)).ker) :
    overlap b c u v ⊆ I \ s := by
  intro j hj
  obtain ⟨hb,hc⟩ := mem_overlap.mp hj
  exact Finset.mem_sdiff.mpr ⟨hv (mem_supp.mpr hc),fun hs =>
    hc (mem_evaluate_ker.mp hk _ (short_local hu (Finset.mem_inter.mpr ⟨mem_supp.mpr hb,hs⟩)))⟩

theorem same_group_iff (hi : i ∈ used a W) (_hj : j ∈ used a W) :
    group a W i = group a W j ↔ W ⊓ (a i).ker = W ⊓ (a j).ker := by
  constructor
  · intro he
    exact (mem_group.mp (he.le (group_self hi))).2
  intro he
  ext k
  rw [mem_group,mem_group,he]

namespace InnerCut
variable (h : InnerCut a b c x z I s W)
include h


theorem omitted_le (hc : (I \ s).card ≤ 3) : finrank F (omittedSpace a x (I \ s)) ≤ 2 := by
  have := h.whole.omitted_dim (show I \ s ⊆ I from Finset.sdiff_subset)
  omega

theorem overlap_bound (hu : u ∈ prevKernel z) (hv : v ∈ nextKernel x) (hv' : supp c v ⊆ I)
    (hn : partner u v ≠ 0) : 2 ≤ (overlap b c u v).card :=
  h.whole.overlap_two (Finset.inter_subset_right.trans hv') (h.flag.left (h.flag.partner_in hu hv)) hn

theorem product_off (hu : u ∈ liftB a b W z s i) (hv : v ∈ nextKernel x)
    (hs : supp c v ⊆ I) (hk : v ∈ (evaluate c (group a W i)).ker) :
    partner u v ∈ omittedSpace a x (I \ s) :=
  h.whole.law.product_mem (overlap_off hu hs hk) (h.flag.left (h.flag.partner_in hu.1 hv))

theorem product_iff (hi : i ∈ used a W) (hj : j ∈ used a W)
    (hu : u ∈ liftB a b W z s i) (hu' : u ∉ Submodule.span F {x})
    (hv : v ∈ liftC a c W x s j) (hv' : v ∉ Submodule.span F {z}) :
    partner u v = 0 ↔ group a W i = group a W j := by
  rw [h.flag.planes_iff hu.1 hu' hv.1 hv',h.flag.B_supported_plane h.whole.law h.active hi hu hu',
    h.flag.C_supported_plane h.whole.law h.active hj hv hv',same_group_iff hi hj]

theorem single_plane (e : BThree a b W z s l r₀) (hc : (I \ s).card ≤ 3)
    (hi : i ∈ used a W) (hv : v ∈ liftC a c W x s i) (hs : supp c v ⊆ I)
    (hn : v ∉ Submodule.span F {z}) :
    omittedSpace a x (I \ s) = W ⊓ (a i).ker := by
  have h₁ : prevKernel z ≤ (omittedSpace a x (I \ s)).comap (partnerR v) := by
    apply e.cover h.whole.law h.flag h.active
    intro k u hu
    change partner u v ∈ omittedSpace a x (I \ s)
    by_cases hx : u ∈ Submodule.span F {x}
    · have hh : u ∈ prevKernel v := (Submodule.span_singleton_le_iff_mem _ _).mpr
        (mem_prev.mpr (mem_next.mp hv.1)) hx
      rw [(partner_eq_zero u v).mpr (mem_next.mpr (mem_prev.mp hh))]
      exact Submodule.zero_mem _
    rcases group_dichotomy a W (l k) i with he|he
    · rw [(h.product_iff (e.basis.active k) hi hu hx hv hn).mpr he]
      exact Submodule.zero_mem _
    exact h.product_off hu hv.1 hs
      (short_kernel ((group_sub _ _ _).trans h.active.le) he hv)
  rw [← h.flag.C_supported_plane h.whole.law h.active hi hv hn]
  symm
  apply Submodule.eq_of_le_of_finrank_le _ ((h.omitted_le hc).trans (h.flag.C_plane hv.1 hn).dim.ge)
  rw [← h.flag.image_v hv.1 hn]
  exact Submodule.map_le_iff_le_comap.mpr h₁

end InnerCut

end
end OctonionRank.RankTwenty
