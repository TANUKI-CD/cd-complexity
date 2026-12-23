module

public import OctonionRank.RankTwenty.SixPlaneCount

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (hz : z ∉ Z) (f : NullFlag Z y x) (hf : BackCut a b c x y I s W Z)
  (m : PlaneB a b W z d w₀)
include hz f hf m


theorem plane_group_kernel (g : OtherB c b Z x y s i) (hj : j ∈ used c Z)
    (hw : w ∈ W) (hs : supp a w ⊆ group c Z i ∪ group c Z j)
    (hu : u ∈ prevKernel z) (hn : u ∉ Submodule.span F {x}) (hg : Fits a b d w u)
    (hr : projDim a W (group c Z i) = 2) : w₀ ∈ (evaluate a (group c Z i)).ker := by
  obtain ⟨v,hv,hv',hi',hj'⟩ := pair_zero_first h.pair.dimZ c i j
  have hk : Disjoint (group c Z i ∪ group c Z j) (supp c v) := by
    apply Finset.disjoint_left.mpr
    intro n hn' hn''
    apply mem_supp.mp hn''
    rcases Finset.mem_union.mp hn' with h₁|h₂
    · exact group_kill hv hi' h₁
    exact group_kill hv hj' h₂
  have hs' : supp b u ∩ s ⊆ group c Z i ∪ group c Z j := by
    intro n hm
    obtain ⟨hb,hs'⟩ := Finset.mem_inter.mp hm
    have nn := mem_supp.mp hb
    rw [fits_iff.mp hg n hs'] at nn
    exact hs (mem_supp.mpr (mul_ne_zero_iff.mp nn).2)
  obtain ⟨k,hk',hku⟩ := h.opposite_nonzero hz f hf hj hu hn hs'
  have ks := h.Z_full.le (group_sub _ _ _ hk')
  rw [fits_iff.mp hg k ks] at hku
  obtain ⟨hkd,hkw⟩ := mul_ne_zero_iff.mp hku
  have hp := h.flag.C_plane (h.right hv) (fun hh => hv' (regular_zero hz hv hh))
  have huv : zorn u v = 0 := h.six.law.rot.disjoint (Finset.disjoint_left.mpr fun _ hb hc =>
    Finset.disjoint_left.mp hk (hs' (Finset.mem_inter.mpr ⟨hb,h.Z_full.le (supp_subset hv hc)⟩)) hc)
  have hw' : w ∈ W ⊓ nextKernel v :=
    ⟨hw,h.six.law.rot.rot.disjoint (Disjoint.mono_right hs hk.symm)⟩
  have hw₀ : w₀ ∈ W ⊓ nextKernel v :=
    ⟨m.kill.1,Pencil.product hv' (h.right hv) h.flag.first.1 (mem_prev.mpr huv)
      hn (h.flag.left m.kill.1) (mem_P.mp (m.kernel h.six.law h.active) _ (hg.short hu))⟩
  have he : W ⊓ (evaluate a (group c Z i)).ker = W ⊓ nextKernel v ⊓ (a k).ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact fun _ hm => ⟨⟨hm.1,h.off_other f g hm.1 hm.2 ⟨hv,hi'⟩⟩,mem_evaluate_ker.mp hm.2 _ hk'⟩
    have := cut_dim _ hw' hkw
    have := hp.dim
    have := projDim_add a W (group c Z i)
    have := h.flag.dim
    omega
  exact (he.ge ⟨hw₀,mem_evaluate_ker.mp m.kill.2 _ (mem_lanes.mpr ⟨ks,hkd⟩)⟩).2

theorem plane_vs_groups (hy : y ∉ W) {k : Labels} (gb : SupportedB a b W z s k)
    (hk : a k w₀ ≠ 0) (g : OtherB c b Z x y s i) (hj : j ∈ used c Z)
    (hsep : Disjoint (group c Z i) (group c Z j)) (hw : w ∈ W) (hn : w ≠ 0)
    (hs : supp a w ⊆ group c Z i ∪ group c Z j) : False := by
  have h₀ := h.other_silent hw hs gb hz
  obtain ⟨u,hu,hg⟩ := fit_exists m.mem hw
  have hu' : u ∉ Submodule.span F {x} := by
    intro he
    have hl := hg.ker.mp ((Submodule.span_singleton_le_iff_mem _ _).mpr h.silent he)
    have hh := (m.line h.flag.dim).le ⟨hw,hl⟩
    exact hk (span_nonzero_mem (Submodule.mem_span_singleton.mp hh).choose_spec.symm hn
      (show w ∈ (a k).ker from h₀))
  have hs' : supp b u ∩ s ⊆ group c Z i ∪ group c Z j := by
    intro n hm
    obtain ⟨hb,hs'⟩ := Finset.mem_inter.mp hm
    have nn := mem_supp.mp hb
    rw [fits_iff.mp hg n hs'] at nn
    exact hs (mem_supp.mpr (mul_ne_zero_iff.mp nn).2)
  obtain ⟨hd,hr⟩ := h.group_four_rank hz f hf hy g hj hsep hu hu' hs'
  exact h.plane_not_four hz f hf m g.active hd (h.plane_group_kernel hz f hf m
    g hj hw hs hu hu' hg hr)

omit f hf in
theorem no_plane {k : Labels} (gb : SupportedB a b W z s k) (hk : a k w₀ ≠ 0) : False := by
  obtain ⟨y,f,hf,hy⟩ := h.regular_back hz
  obtain ⟨i,j,w,g,hj,hsep,hw,hn,hs⟩ := BackCut.regular_pair hf hy
  exact h.plane_vs_groups hz f hf m hy gb hk g hj hsep hw hn hs

omit f hf m in
theorem B_pair : ∃ i j, SupportedB a b W z s i ∧ SupportedB a b W z s j ∧
    Disjoint (group a W i) (group a W j) := by
  apply h.B_shape.resolve_right
  rintro ⟨i,g,d,hd,hr,w,hw,hn⟩
  exact h.no_plane hz (show PlaneB a b W z d w from
    ⟨hd,hr,hw,fun he => hn (by rw [he,map_zero])⟩) g hn


end SixCut

end
end OctonionRank.RankTwenty
