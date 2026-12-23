module

public import OctonionRank.RankTwenty.FixedLabel

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


/-- A possible failure of spanning after one row is deleted. -/
structure FixedTen (a b c : Factors F) (x : Vec 8 F) (I s D : LabelSet)
    (Z : Space F) : Prop extends Five a b c x I where
  sub : s ⊆ I
  size : s.card = 12
  area : D ⊆ s
  ten : D.card = 10
  dimZ : finrank F Z = 3
  right : Z ≤ nextKernel x
  live : used c Z = s
  small : projDim a (prevKernel x) D ≤ 3
  compare : ∀ G ⊆ D, projDim a (prevKernel x) G ≤ projDim c Z G

namespace Five
variable (h : Five a b c x I)
include h

variable [IsAlgClosed F]


theorem fixed_ten : ∃ s D Z, FixedTen a b c x I s D Z := by
  obtain ⟨u,hu⟩ := h.light_exists
  obtain ⟨i,hi⟩ := h.Q_active hu.1 hu.2.1
  have hh := h.heavy_of_light hu hi
  let Q := nextKernel x
  let B := used c Q ∩ I
  let Y := cutRow c Q i
  let D := afterRow c Q I i
  have hs : D ⊆ B := afterRow_sub _ _ _ _
  have hg : B \ D ⊆ supp c u ∩ I := by
    intro j hj
    obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hj,hI⟩ := Finset.mem_inter.mp hj
    apply Finset.mem_inter.mpr
    refine ⟨mem_supp.mpr fun he => ?_,hI⟩
    obtain ⟨w,hw,ha⟩ := mem_used.mp hj
    let r := c i w / c i u
    have hx := mem_supp.mp (Finset.mem_inter.mp hi).1
    have hy : w - r • u ∈ Y := by
      refine ⟨Q.sub_mem hw (Q.smul_mem r hu.1),mem_ker.mpr ?_⟩
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hx,sub_self]
    exact hn (Finset.mem_inter.mpr ⟨mem_used.mpr ⟨_,hy,by
      rwa [map_sub,map_smul,he,smul_zero,sub_zero]⟩,hI⟩)
  have h₂ := (Finset.card_le_card hg).trans hu.2.2
  have hm : 12 ≤ B.card := h.Q_many
  have hc := Finset.card_sdiff_add_card_eq_card hs
  have hd : projDim a (prevKernel x) D ≤ 3 := h.heavy_plane hh (show 8 < D.card by omega)
  have hB : B ⊆ I := Finset.inter_subset_right
  have hl := h.plane_bound (hs.trans hB) hd
  have ht : D.card = 10 := by omega
  have h₁ : B.card = 12 := by omega
  have he : B \ D = supp c u ∩ I := Finset.eq_of_subset_of_card_le hg (by
    have := hu.2.2
    omega)
  have hz : u ∈ (evaluate c D).ker := by
    apply mem_evaluate_ker.mpr
    intro j hj
    apply notMem_supp.mp
    intro hv
    exact (Finset.mem_sdiff.mp (he.ge (Finset.mem_inter.mpr ⟨hv,hB (hs hj)⟩))).2 hj
  obtain ⟨Z,hz',hdz⟩ := h.spaceZ
  have hZ : Z ≤ Q := hz'.trans h.shortC
  have hU := (used_mono hz').trans (cutBy_used _ _)
  have hm' := h.Z_large hz' hdz
  have hs' : used c Z = B := Finset.eq_of_subset_of_card_le
    (Finset.subset_inter (used_mono hZ) hU) (by omega)
  have hu' : u ∉ Z := by
    intro he'
    have ht' := h.Z_weight (hz' he') hu.2.1
    have hh := hu.2.2
    rw [Finset.inter_eq_left.mpr (cutBy_mem.mp (hz' he'))] at hh
    omega
  refine ⟨B,D,Z,h,hB,h₁,hs,ht,hdz,hZ,hs',hd,fun G hG => ?_⟩
  obtain ⟨q,g⟩ := choose_general h.base a b
  obtain ⟨d,hd',he'⟩ := h.target hh q g
  have hq := (subrank_match hd' (hG.trans he'.ge)).trans
    (projDim_mono c (show Y ≤ Q from inf_le_left) G)
  rw [g.rank,min_eq_left ((projDim_sub a _ hG).trans hd)] at hq
  have hh' := projDim_sup_le c Z (Submodule.span F {u}) G
  rw [add_line_eq hZ (by rw [hdz,next_dim h.base]) hu.1 hu',
    projDim_of_zero ((Submodule.span_singleton_le_iff_mem _ _).mpr (ker_mono c hG hz)),
    add_zero] at hh'
  exact hq.trans hh'

end Five

end
end OctonionRank.RankTwenty
