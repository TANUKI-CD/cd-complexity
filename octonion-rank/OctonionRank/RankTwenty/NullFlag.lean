module

public import OctonionRank.RankTwenty.SmallOverlap

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- A singular three-space together with both of its distinguished
kernel points. The representatives of the two lines are arbitrary. -/
structure NullFlag (W : Space F) (x z : Vec 8 F) : Prop where
  first : Point x
  last : Point z
  left : W ≤ prevKernel x
  right : W ≤ nextKernel z
  dim : finrank F W = 3

theorem nullFlag_of_prev (hx : Point x) (hle : W ≤ prevKernel x) (hd : finrank F W = 3) :
    ∃ z, NullFlag W x z := by
  obtain ⟨e⟩ := frame_exists W ((prev_singular hx.1).restrict hle) hd
  exact ⟨e.Z,hx,e.Z_point,hle,e.Z_common,hd⟩

theorem nullFlag_of_next (hz : Point z) (hle : W ≤ nextKernel z) (hd : finrank F W = 3) :
    ∃ x, NullFlag W x z := by
  obtain ⟨e⟩ := frame_exists W ((next_singular hz.1).restrict hle) hd
  exact ⟨e.X,e.X_point,hz,e.X_common,hle,hd⟩

namespace NullFlag
variable (f : NullFlag W x z)
include f

theorem sing : Singular W := (prev_singular f.first.1).restrict f.left

theorem product : zorn x z = 0 := common_zero f.sing (by rw [f.dim]; decide)
  (mem_N_iff.mpr f.left) (mem_P_iff.mpr f.right)

theorem space : W = sectionAt x z :=
  Submodule.eq_of_le_of_finrank_le (le_inf f.left f.right)
    (by rw [f.dim,sectionAt,inf_comm,pair_inter_next f.last (mem_prev.mpr f.product) f.first.1])

theorem lineB : commonN W = Submodule.span F {x} :=
  commonN_three f.sing f.dim.ge (mem_N_iff.mpr f.left) f.first.1

theorem lineC : commonP W = Submodule.span F {z} :=
  commonP_three f.sing f.dim.ge (mem_P_iff.mpr f.right) f.last.1

theorem kerB (h : Law a b c) (hs : used a W ⊆ s) : (evaluate b s).ker ≤ Submodule.span F {x} :=
  (ker_mono b hs).trans ((h.commonN_ker _).trans f.lineB.le)

theorem kerC (h : Law a b c) (hs : used a W ⊆ s) : (evaluate c s).ker ≤ Submodule.span F {z} :=
  (ker_mono c hs).trans ((h.commonP_ker _).trans f.lineC.le)

theorem fourB (h : Law a b c) (hs : used a W ⊆ s) : (evaluate b s).ker ≤ prevKernel z :=
  (f.kerB h hs).trans ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr f.product))

theorem fourC (h : Law a b c) (hs : used a W ⊆ s) : (evaluate c s).ker ≤ nextKernel x :=
  (f.kerC h hs).trans ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr f.product))

theorem rankB (h : Law a b c) (hs : used a W ⊆ s) :
    7 ≤ localRank b s ∧ (localRank b s = 7 ↔ x ∈ (evaluate b s).ker) :=
  rank_seven_of_line f.first.1 (f.kerB h hs)

theorem rankC (h : Law a b c) (hs : used a W ⊆ s) :
    7 ≤ localRank c s ∧ (localRank c s = 7 ↔ z ∈ (evaluate c s).ker) :=
  rank_seven_of_line f.last.1 (f.kerC h hs)

theorem localB (h : Law a b c) (hs : used a W ⊆ s) :
    projDim b (prevKernel z) s + 4 = localRank b s :=
  dim_local_four (prev_dim f.last) (f.fourB h hs)

theorem localC (h : Law a b c) (hs : used a W ⊆ s) :
    projDim c (nextKernel x) s + 4 = localRank c s :=
  dim_local_four (next_dim f.first) (f.fourC h hs)

theorem koszul [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) (hs : used a W = s) :
    3 * (localRank b s + localRank c s) ≤ matchDim a b W (prevKernel z) s +
      matchDim a c W (nextKernel x) s + 2 * s.card + 15 := by
  obtain ⟨e⟩ := frame_exists W f.sing f.dim
  have hh := h.koszul h2 e
  rwa [(kernel_span_eq (e.commonN_eq.symm.trans f.lineB)).1,
    (kernel_span_eq (e.commonP_eq.symm.trans f.lineC)).2,hs] at hh

end NullFlag

theorem matchDim_proj [Infinite F] (b : Factors F) (P : Space F) (hs : used a W = s) :
    matchDim a b W P s ≤ projDim b P s := by
  rw [← hs]
  exact matchDim_le _ _ _ _

end
end OctonionRank.RankTwenty
