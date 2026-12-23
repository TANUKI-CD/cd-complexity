module

public import OctonionRank.RankTwenty.FourTools

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


variable {d : I → F} {k : ℕ}

theorem lanes_nonempty (hd : d ≠ 0) : (lanes I d).Nonempty := by
  by_contra hn
  exact hd (funext fun i => by
    change d i = 0
    by_contra hi
    exact hn ⟨i,lanes_mem.mpr hi⟩)

theorem match_subrank (hd : d ∈ multiplierSpace a b W P I)
    (hg : G ⊆ lanes I d) :
    projDim a W G ≤ projDim b (shortened b P I (lanes I d)) G := by
  let t : G → I := fun i => ⟨i,lanes_sub _ _ (hg i.property)⟩
  let f : G → F := fun i => d (t i)
  have he : G = lanes G f := by
    apply Finset.Subset.antisymm _ (lanes_sub _ _)
    intro i hi
    exact mem_lanes.mpr ⟨hi,(lanes_mem (i := t ⟨i,hi⟩)).mp (hg hi)⟩
  have hr : (scaleRows (restricted a W G) f).range ≤
      (shortened b P I (lanes I d)).map (evaluate b G) := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨v,hv,he'⟩ := matching_short hd (mem_range_self _ w)
    exact ⟨v,hv,funext fun i => congrFun he' (t i)⟩
  have h := Submodule.finrank_mono hr
  rw [← lanes_rank,← he] at h
  exact h

theorem match_short_rank (hd : d ∈ multiplierSpace a b W P I) :
    projDim a W (lanes I d) ≤ projDim b (shortened b P I (lanes I d)) I := by
  unfold projDim
  rw [lanes_rank]
  exact Submodule.finrank_mono (matching_short hd)

theorem match_live (hs : I ⊆ used a W) (hd : d ∈ multiplierSpace a b W P I) :
    used b (shortened b P I (lanes I d)) ∩ I = lanes I d := by
  apply Finset.Subset.antisymm (used_shortened _ _ _ _)
  intro i hi
  obtain ⟨his,hni⟩ := mem_lanes.mp hi
  obtain ⟨u,hu,hau⟩ := mem_used.mp (hs his)
  obtain ⟨v,hv,he⟩ := matching_short hd
    (show scaleRows (restricted a W I) d ⟨u,hu⟩ ∈ (scaleRows (restricted a W I) d).range
      from mem_range_self _ _)
  refine Finset.mem_inter.mpr ⟨mem_used.mpr ⟨v,hv,?_⟩,his⟩
  have he' : b i v = d ⟨i,his⟩ * a i u := congrFun he ⟨i,his⟩
  rw [he']
  exact mul_ne_zero hni hau

theorem PivotFamily.p_notin (p : PivotsOn a b W P I k) {i j : Fin k} (hne : i ≠ j) :
    (p.p i : Labels) ∉ lanes I (p.d j) := by
  rw [lanes_mem,p.at_p]
  simp [hne]

theorem PivotFamily.p_in (p : PivotsOn a b W P I k) (i : Fin k) :
    (p.p i : Labels) ∈ lanes I (p.d i) := by rw [lanes_mem,p.at_p]; simp

theorem PivotFamily.d_ne (p : PivotsOn a b W P I k) (i : Fin k) : p.d i ≠ 0 :=
  fun he => (lanes_mem.mp (p.p_in i)) (congrFun he (p.p i))

theorem Pencil.product {w : Vec 8 F} (hz : z ≠ 0) (hx : x ∈ prevKernel z)
    (hx' : x ≠ 0) (hu : u ∈ prevKernel z) (hn : u ∉ Submodule.span F {x})
    (hw : w ∈ prevKernel x) (hw' : w ∈ prevKernel u) : w ∈ nextKernel z := by
  let R := Submodule.span F {x} ⊔ Submodule.span F {u}
  have hr : R ≤ prevKernel z := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
  have hp : Pencil R := ⟨(prev_singular hz).restrict hr,by
    rw [show R = _ from rfl,span_grow hn,finrank_span_singleton hx']⟩
  have hwR : R ≤ nextKernel w := sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr (mem_prev.mp hw)))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr (mem_prev.mp hw')))
  exact hp.incident (mem_N_iff.mpr hr) (mem_P_iff.mpr hwR)

namespace SilentFour
variable (r : SilentFour a b c x I) (g : GeneralCut a b x z)
include r g

theorem cut_active : used a (sectionAt x z) = I := g.full.trans r.active

theorem cutB_dim : projDim b (prevKernel z) I = 3 := by
  have hk : (evaluate b I).ker ≤ prevKernel z := by
    rw [r.kerB]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr g.incident
  have h := dim_local_four (prev_dim g.tip) hk
  rw [r.ranks.1] at h
  unfold projDim
  omega

/-- A nonzero matched image in B has three-dimensional evaluation.
An input killed by the used first rows is incident with both x and
that image, hence with z, contrary to the choice of cut. -/
theorem cutB_full (hd : d ∈ multiplierSpace a b (sectionAt x z) (prevKernel z) I)
    (hn : d ≠ 0) : projDim a (sectionAt x z) (lanes I d) = 3 := by
  obtain ⟨i,hi⟩ := lanes_nonempty hn
  have he := match_live (r.cut_active g).ge hd
  have hh := Finset.mem_inter.mp (he.ge hi)
  obtain ⟨v,hv,hbv⟩ := mem_used.mp hh.1
  have hv' : v ∉ Submodule.span F {x} := fun hv' =>
    hbv (mem_evaluate_ker.mp (r.kerB.ge hv') i hh.2)
  have hle : prevKernel x ⊓ (evaluate a (lanes I d)).ker ≤ nextKernel z := by
    intro w hw
    apply Pencil.product g.tip.1 g.incident r.base.1 hv.1 hv' hw.1
    apply mem_prev.mpr
    apply r.law.disjoint
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact mem_supp.mp hj (mem_evaluate_ker.mp hw.2 j (he.le
      (Finset.mem_inter.mpr ⟨supp_subset hv hj',r.H_labels hw.1 hj⟩)))
  have hl := projDim_add a (prevKernel x) (lanes I d)
  rw [g.avoid _ hle,finrank_bot,prev_dim r.base] at hl
  rw [g.rank]
  omega

theorem cutB_one : matchDim a b (sectionAt x z) (prevKernel z) I ≤ 1 := by
  by_contra! hn
  have h : 2 ≤ matchDim a b (sectionAt x z) (prevKernel z) (used a (sectionAt x z)) := by
    rw [r.cut_active g]
    exact hn
  obtain ⟨p⟩ := pick_on h
  rw [r.cut_active g] at p
  have hh := p.first_dim 0
  change projDim a _ _ + 2 ≤ projDim b _ _ + 1 at hh
  rw [r.cutB_dim g,r.cutB_full g (p.mem 0) (p.d_ne 0)] at hh
  omega

end SilentFour

end
end OctonionRank.RankTwenty
