module

public import OctonionRank.RankTwenty.SixSource

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


/-- A rank-two B match with its kernel point. -/
structure PlaneB (a b : Factors F) (W : Space F) (z : Vec 8 F) {s : LabelSet}
    (d : s → F) (w₀ : Vec 8 F) : Prop where
  mem : d ∈ multiplierSpace a b W (prevKernel z) s
  rank : projDim a W (lanes s d) = 2
  kill : w₀ ∈ W ⊓ (evaluate a (lanes s d)).ker
  ne : w₀ ≠ 0

namespace PlaneB
variable (m : PlaneB a b W z d w₀)
include m

theorem line (hd : finrank F W = 3) :
    W ⊓ (evaluate a (lanes s d)).ker = Submodule.span F {w₀} := by
  have := projDim_add a W (lanes s d)
  have := m.rank
  exact line_eq_of_one m.kill m.ne (by omega)

theorem kernel (h : Law a b c) (hs : used a W = s) :
    w₀ ∈ commonP (shortened b (prevKernel z) s (lanes s d)) :=
  mem_P.mpr fun _ hu => ker_of_support h hs.le m.kill hu.2

end PlaneB

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


variable (m : PlaneB a b W z d w₀)
include m

omit [Infinite F] in
theorem B_plane_dim : finrank F (shortened b (prevKernel z) s (lanes s d)) = 3 :=
  (h.flag.B_short_exact h.six.law h.active.le h.silent m.mem).trans (by rw [m.rank])

theorem B_plane_center (hv : v ∈ Z) (hk : v ∈ (evaluate c (lanes s d)).ker) :
    v ∈ Submodule.span F {z} := by
  have hl := short_le b (prevKernel z) s (lanes s d)
  rw [← commonN_three ((prev_singular h.flag.last.1).restrict hl) (h.B_plane_dim m).ge
    (mem_N_iff.mpr hl) h.flag.last.1]
  exact mem_N.mpr fun _ hu => h.B_local_kill (short_local hu) hv hk

theorem B_plane_fit (hv : v ∈ Z) (hf : Fits a c e w₀ v) : v ∈ Submodule.span F {z} := by
  apply h.B_plane_center m hv
  apply mem_evaluate_ker.mpr
  intro i hi
  rw [fits_iff.mp hf i (lanes_sub _ _ hi),mem_evaluate_ker.mp m.kill.2 _ hi,mul_zero]

theorem source_B_onto (he : e ∈ multiplierSpace a c W (nextKernel x) s)
    (hn : w₀ ∉ fitSource a c W Z e) (hu : u ∈ shortened b (prevKernel z) s (lanes s d)) :
    ∃ w ∈ W, Fits a b d w u ∧ ∃ v ∈ Z, Fits a c e w v := by
  obtain ⟨w,hw,hf⟩ := fit_inverse m.mem (h.flag.B_short_rank h.six.law h.active.le h.silent _) hu
  obtain ⟨p,hp,q,hq,h₀⟩ := Submodule.mem_sup.mp ((h.source_sum he m.kill.1 hn).ge hw)
  obtain ⟨hp',ht⟩ := mem_source.mp hp
  refine ⟨p,hp',?_,ht⟩
  have hk := (m.line h.flag.dim).ge hq
  intro i
  rw [hf i,← h₀,map_add,mul_add]
  have hm : d i * a i q = 0 := by
    by_cases hne : d i = 0
    · rw [hne,zero_mul]
    rw [mem_evaluate_ker.mp hk.2 i (lanes_mem.mpr hne),mul_zero]
  rw [hm,add_zero]

theorem plane_cross (he : e ∈ multiplierSpace a c W (nextKernel x) s)
    (hn : w₀ ∉ fitSource a c W Z e) (hw : w ∈ W) (hv : v ∈ Z)
    (hf : Fits a c e w v) : zorn v w₀ = 0 := by
  by_contra hz
  obtain ⟨u,hu,hg⟩ := fit_exists m.mem hw
  have hl := short_le b (prevKernel z) s (lanes s d)
  have hx := ker_short (h.flag.fourB h.six.law h.active.le) (lanes s d) h.silent
  have hnu : u ∉ Submodule.span F {x} := by
    intro hh
    have hk := hg.ker.mp ((Submodule.span_singleton_le_iff_mem _ _).mpr h.silent hh)
    have hc := h.B_plane_center m hv (mem_evaluate_ker.mpr fun i hi => by
      rw [fits_iff.mp hf i (lanes_sub _ _ hi),mem_evaluate_ker.mp hk i hi,mul_zero])
    exact hz ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show z ∈ prevKernel w₀ from h.flag.right m.kill.1) hc)
  apply h.flag.no_cross hl hx (h.B_plane_dim m) (m.kernel h.six.law h.active) m.ne
    (h.right hv) hz (hg.short hu) hnu
  intro u' hu'
  obtain ⟨w',_,hg',v',hv',hf'⟩ := h.source_B_onto m he hn hu'
  rw [h.cross_swap hv hv' hg hg' hf hf']
  exact partner_mem (prev_singular h.flag.last.1 _ hu) v'

/-- A group off the rank-two B block prevents any C match from
having rank three after projection modulo the central point. -/
theorem plane_C_center (g : SupportedB a b W z s i) (hi : a i w₀ ≠ 0)
    (he : e ∈ multiplierSpace a c W (nextKernel x) s) :
    ∃ w ∈ W, w ≠ 0 ∧ ∃ v ∈ Z, Fits a c e w v ∧ v ∈ Submodule.span F {z} := by
  by_cases hn : w₀ ∈ fitSource a c W Z e
  · obtain ⟨_,v,hv,hf⟩ := mem_source.mp hn
    exact ⟨_,m.kill.1,m.ne,v,hv,hf,h.B_plane_fit m hv hf⟩
  obtain ⟨w,hw,hn',h₀,v,hv,hf⟩ := h.source_kill he i
  exact ⟨w,hw,hn',v,hv,hf,center_of_plane h.flag (h.off_fit g hv hw hf h₀)
    m.kill.1 hi (h.plane_cross m he hn hw hv hf)⟩


end SixCut

end
end OctonionRank.RankTwenty
