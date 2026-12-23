module

public import OctonionRank.RankTwenty.SixTracePair

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem pair_triple (hz : z ∉ Z) (g : SupportedB a b W z s i)
    (g' : SupportedB a b W z s j) (hd : Disjoint (group a W i) (group a W j)) :
    (group a W i).card = 3 := by
  have h₄ := h.B_group_four g.active
  have h₃ := h.B_group_three hz g
  by_contra hne
  have he : (group a W i).card = 4 := by omega
  obtain ⟨w,hw,hn,hi,hj⟩ := pair_zero_first h.flag.dim a i j
  obtain ⟨r,hr,hr',hs⟩ := h.pair_short hz g g' hd
  have hh := pair_disjoint hw hi hj hs
  obtain ⟨t,p,q,m,hp⟩ := h.trace_pair hz g g' hd he hw hn hi hj
  have hrp : r ∉ Submodule.span F {p} := by
    intro hm
    have hs' : supp c r ⊆ group a W i := fun k hk =>
      (Finset.mem_union.mp (hs hk)).resolve_right fun hj' => mem_supp.mp hk
        (mem_evaluate_ker.mp ((Submodule.span_singleton_le_iff_mem _ _).mpr hp hm) _ hj')
    have := (h.pair.lowC _ ⟨hr',h.pair.right _ hr⟩).trans (Finset.card_le_card hs')
    omega
  obtain ⟨_,k,l,f,d,d',hkl,hk,hl,hk',hl'⟩ := h.opposite_cover hz hw hn hr hr' hh
  obtain ⟨v,hv⟩ := exists_polar_eq_one h.flag.first.1
  have hw' := h.six.law.rot.rot.disjoint hh.symm
  exact h.trace_false m f d d' hkl (h.trace_entry_ne m d hv hk' hr hw' hk hrp)
    (h.trace_entry_ne m d' hv hl' hr hw' hl hrp)

/-- At minimum six the pairing between the two cuts has rank two. -/
theorem singular_pairing : z ∈ Z := by
  by_contra hz
  obtain ⟨i,j,g,g',hd⟩ := h.B_pair hz
  obtain ⟨r,hr,hr',hs⟩ := h.pair_short hz g g' hd
  have h₆ : (supp c r).card ≤ 6 := by
    apply (Finset.card_le_card hs).trans
    rw [Finset.card_union_of_disjoint hd,h.pair_triple hz g g' hd,
      h.pair_triple hz g' g hd.symm]
  obtain ⟨w,hw,hn,hi,hj⟩ := pair_zero_first h.flag.dim a i j
  have hh := pair_disjoint hw hi hj hs
  obtain ⟨y,f,hf,hy⟩ := h.regular_back hz
  have hy' : conjEquiv y ∉ conjugateSpace W := fun h => hy (conjugate_mem.mp h)
  obtain ⟨k,l,d,d',hd'⟩ := hf.B_pair hy'
  have hk := h.other_kills f hy (BackCut.transfer hf d) hw hr hn hh
  have hl := h.other_kills f hy (BackCut.transfer hf d') hw hr hn hh
  have hc := Finset.card_le_card (hf.B_secant hy' d d' hd' (conjugate_mem.mpr hr)
    (conjEquiv.map_ne_zero_iff.mpr hr') (by rwa [pull_apply,conj_twice])
    (by rwa [pull_apply,conj_twice]))
  rw [supp_pull,conj_twice,Finset.card_union_of_disjoint hd',
    hf.pair_triple hy' d d' hd',hf.pair_triple hy' d' d hd'.symm] at hc
  have := Finset.card_sdiff_add_card_eq_card ((supp_subset (a := c) hr).trans h.Z_full.le)
  have := h.thirteen
  omega


end SixCut

end
end OctonionRank.RankTwenty
