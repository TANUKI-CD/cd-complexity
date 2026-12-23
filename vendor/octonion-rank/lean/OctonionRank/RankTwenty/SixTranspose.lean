module

public import OctonionRank.RankTwenty.SixDoubles

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


/-- Group support viewed from the Z side in the original coordinates. -/
structure OtherB (c b : Factors F) (Z : Space F) (x y : Vec 8 F) (s : LabelSet)
    (i : Labels) : Prop where
  active : i ∈ used c Z
  witness : ∃ u ∈ nextKernel y, u ∉ Submodule.span F {x} ∧ supp b u ∩ s ⊆ group c Z i

abbrev BackCut (a b c : Factors F) (x y : Vec 8 F) (I s : LabelSet) (W Z : Space F) :=
  SixCut (pull c conjEquiv) (pull b conjEquiv) (pull a conjEquiv)
    (conjEquiv x) (conjEquiv y) I s (conjugateSpace Z) (conjugateSpace W)

namespace BackCut
variable (f : BackCut a b c x y I s W Z)
include f

theorem transfer (g : SupportedB (pull c conjEquiv) (pull b conjEquiv)
    (conjugateSpace Z) (conjEquiv y) s i) : OtherB c b Z x y s i := by
  obtain ⟨u,hu,hn⟩ := f.B_choose g
  have hh := short_local hu
  rw [supp_pull,conjugate_group] at hh
  have hi := g.active
  rw [conjugate_used] at hi
  refine ⟨hi,_,conj_mem_prev.mp (by rw [conj_twice]; exact hu.1),?_,hh⟩
  intro hm
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
  have he := congrArg conjEquiv ht
  rw [map_smul,conj_twice] at he
  exact hn (Submodule.mem_span_singleton.mpr ⟨t,he⟩)

theorem local_mem (hi : i ∈ used c Z) (hu : supp b u ∩ s ⊆ group c Z i) :
    u ∈ nextKernel y := by
  apply conj_mem_prev.mp
  refine f.B_local_mem (i := i) (by rwa [conjugate_used]) ?_
  rwa [supp_pull,conj_twice,conjugate_group]

theorem regular_pair [Infinite F] (hy : y ∉ W) :
    ∃ i j w, OtherB c b Z x y s i ∧ j ∈ used c Z ∧
      Disjoint (group c Z i) (group c Z j) ∧ w ∈ W ∧ w ≠ 0 ∧
      supp a w ⊆ group c Z i ∪ group c Z j := by
  obtain ⟨i,j,w,g⟩ := f.regular_groups (fun h => hy (conjugate_mem.mp h))
  have hj := g.active
  have hd := g.sep
  have hs := g.short
  rw [conjugate_used] at hj
  rw [conjugate_group,conjugate_group] at hd
  rw [supp_pull,conjugate_group,conjugate_group] at hs
  exact ⟨i,j,_,f.transfer g.first,hj,hd,mem_conjugateSpace.mp g.mem,
    conjEquiv.map_ne_zero_iff.mpr g.ne,hs⟩

end BackCut

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem other_four (hi : i ∈ used c Z) : (group c Z i).card ≤ 4 := by
  obtain ⟨_,_,f,_⟩ := h.opposite
  have hh := f.B_group_four (i := i) (by rwa [conjugate_used])
  rwa [conjugate_group] at hh

theorem regular_back (hz : z ∉ Z) :
    ∃ y, NullFlag Z y x ∧ BackCut a b c x y I s W Z ∧ y ∉ W := by
  obtain ⟨y,g,f,he⟩ := h.opposite
  exact ⟨y,g,f,fun hh => hz (he.mp (conjugate_mem.mpr hh))⟩

omit [Infinite F] in
theorem intrinsic_inter (hz : z ∉ Z) (f : NullFlag Z y x)
    (hu : u ∈ prevKernel z) (hu' : u ∈ nextKernel y) : u ∈ Submodule.span F {x} := by
  by_contra hn
  have hp := span_pair_pencil (prev_singular h.flag.last.1) (mem_prev.mpr h.flag.product)
    h.flag.first.1 hu hn
  apply hz
  rw [f.space]
  refine ⟨hp.incident ?_ ?_,h.flag.product⟩
  · rw [mem_N_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,
      Submodule.span_singleton_le_iff_mem]
    exact ⟨h.flag.product,hu⟩
  rw [mem_P_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,
    Submodule.span_singleton_le_iff_mem]
  exact ⟨f.product,hu'⟩

theorem off_other (f : NullFlag Z y x) (g : OtherB c b Z x y s i) (hw : w ∈ W)
    (hk : w ∈ (evaluate a (group c Z i)).ker) : Z ⊓ (c i).ker ≤ prevKernel w := by
  obtain ⟨u,hu,hn,hs⟩ := g.witness
  let T := Submodule.span F {x} ⊔ Submodule.span F {u}
  have hp := span_pair_pencil (next_singular f.first.1) (mem_next.mpr f.product)
    h.flag.first.1 hu hn
  have hw' : w ∈ commonP T := by
    rw [mem_P_iff]
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (h.flag.left hw))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr (h.six.law.disjoint ?_)))
    exact Finset.disjoint_left.mpr fun k ha hb => mem_supp.mp ha (mem_evaluate_ker.mp hk _
      (hs (Finset.mem_inter.mpr ⟨hb,h.active.le (supp_subset hw ha)⟩)))
  intro v hv
  apply mem_prev.mpr
  apply hp.incident _ hw'
  rw [mem_N_iff]
  refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (h.right hv.1))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr (h.six.law.rot.disjoint ?_)))
  exact Finset.disjoint_left.mpr fun k hb hc => mem_supp.mp hc (group_kill hv.1 hv.2
    (hs (Finset.mem_inter.mpr ⟨hb,h.Z_full.le (supp_subset hv.1 hc)⟩)))


end SixCut

end
end OctonionRank.RankTwenty
