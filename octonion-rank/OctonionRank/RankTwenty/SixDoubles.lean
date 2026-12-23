module

public import OctonionRank.RankTwenty.SixPlaneCross

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


/-- A vector of the opposite cut supported on two groups.
The first group supports a B vector as well. -/
structure TwoGroups (a b c : Factors F) (W Z : Space F) (z : Vec 8 F)
    (s : LabelSet) (i j : Labels) (v : Vec 8 F) : Prop where
  first : SupportedB a b W z s i
  active : j ∈ used a W
  sep : Disjoint (group a W i) (group a W j)
  mem : v ∈ Z
  ne : v ≠ 0
  short : supp c v ⊆ group a W i ∪ group a W j

theorem SupportedB.same (g : SupportedB a b W z s i) (hj : j ∈ used a W)
    (he : group a W i = group a W j) : SupportedB a b W z s j :=
  ⟨hj,by unfold liftB; rw [← he]; exact g.pencil⟩

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem double_of_small (ht : 2 ≤ matchDim a c W (nextKernel x) s)
    (hd : ∀ d ∈ multiplierSpace a c W (nextKernel x) s, projDim a W (lanes s d) ≤ 2) :
    ∃ i j v u, DoubleC a c W Z x s i j v u := by
  rw [← h.active] at ht
  obtain ⟨p⟩ := pick_on ht
  rw [h.active] at p
  have hs (i : Fin 2) : projDim a W (lanes s (p.d i)) ≤ 1 := by
    obtain ⟨j,hj⟩ : ∃ j : Fin 2, j ≠ i := by fin_cases i <;> decide
    obtain ⟨d,hd',he⟩ := exists_full_lanes (p.mem j) (p.mem i)
    have hh := h.C_line_small (hd d hd')
    rw [he] at hh
    have := p.add_lane (p.p_notin hj)
    have := (match_short_rank (p.mem i)).trans (projDim_le_dim _ _ _)
    omega
  obtain ⟨_,_,hh⟩ := h.double_of_pivots p hs
  exact ⟨_,_,_,_,hh⟩

theorem regular_double (hz : z ∉ Z) : ∃ i j v u, DoubleC a c W Z x s i j v u := by
  have ht := (h.regular_matches hz).2.ge
  rcases h.B_shape with ⟨_,_,g,f,hs⟩|⟨i,g,d,hd,hr,w,hw,hn⟩
  · rw [← h.active] at ht
    obtain ⟨p⟩ := pick_on ht
    rw [h.active] at p
    exact h.pair_double hz g f hs p
  apply h.double_of_small ht
  intro e he
  by_contra! h₃
  have m : PlaneB a b W z d w := ⟨hd,hr,hw,fun h => hn (by rw [h,map_zero])⟩
  obtain ⟨t,ht',hnt,v,hv,hf,hc⟩ := h.plane_C_center m g hn he
  exact fit_nonzero ht' hnt hf (h.flag.dim.le.trans h₃) (regular_zero hz hv hc)

theorem B_group_two (g : SupportedB a b W z s i) : 2 ≤ (group a W i).card := by
  have hh := h.six.law.rot.weight_two g.pencil.dim.ge
  have hs := short_card b (prevKernel z) s (group a W i)
  have := h.thirteen
  change 8 ≤ (used b (shortened b (prevKernel z) s (group a W i))).card at hh
  rw [Fintype.card_fin] at hs
  omega

theorem double_support (g : DoubleC a c W Z x s i j v u) :
    supp c (v-u) ⊆ group a W i ∪ group a W j := by
  intro l hl
  have hs := h.Z_full.le (supp_subset g.diff hl)
  by_contra hm
  rw [Finset.mem_union,not_or] at hm
  exact mem_supp.mp hl (by rw [map_sub,(mem_short.mp g.first.mem).2 _ hs hm.1,
    (mem_short.mp g.second.mem).2 _ hs hm.2,sub_zero])

omit [Infinite F] in
theorem double_pos (g : DoubleC a c W Z x s i j v u) : v-u ≠ 0 :=
  fun he => h.double_noncentral g (he.symm ▸ Submodule.zero_mem _)

theorem double_large (g : DoubleC a c W Z x s i j v u) :
    6 ≤ (group a W i ∪ group a W j).card :=
  (h.pair.lowC _ ⟨h.double_pos g,h.pair.right _ g.diff⟩).trans (Finset.card_le_card (h.double_support g))

theorem zero_bound (hw : w ∈ W) (hn : w ≠ 0) (hg : G ⊆ s) (hk : w ∈ (evaluate a G).ker) :
    G.card ≤ 7 := by
  have hs : supp a w ⊆ s \ G := fun _ hi => Finset.mem_sdiff.mpr
    ⟨h.active.le (supp_subset hw hi),fun h => mem_supp.mp hi (mem_evaluate_ker.mp hk _ h)⟩
  have := (h.pair.lowA _ ⟨hn,h.flag.sing _ hw⟩).trans (Finset.card_le_card hs)
  have := Finset.card_sdiff_add_card_eq_card hg
  have := h.thirteen
  omega

theorem double_groups (g : DoubleC a c W Z x s i j v u)
    {k : Labels} (f : SupportedB a b W z s k) :
    group a W k = group a W i ∨ group a W k = group a W j := by
  rcases group_dichotomy a W k i with hki|hki
  · exact Or.inl hki
  rcases group_dichotomy a W k j with hkj|hkj
  · exact Or.inr hkj
  obtain ⟨w,hw,hn,hi,hj⟩ := pair_zero_first h.flag.dim a i j
  have hk := h.double_contains_B g f hw hi hj
  have hu := h.zero_bound hw hn ((Finset.union_subset (group_sub a W k)
    (Finset.union_subset (group_sub a W i) (group_sub a W j))).trans h.active.le)
    (mem_evaluate_ker.mpr (by
      intro l hl
      simp only [Finset.mem_union] at hl
      rcases hl with hl|hl|hl
      · exact group_kill hw hk hl
      · exact group_kill hw hi hl
      exact group_kill hw hj hl))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hki,hkj⟩)] at hu
  have := h.B_group_two f
  have := h.double_large g
  omega

theorem regular_groups (hz : z ∉ Z) : ∃ i j v, TwoGroups a b c W Z z s i j v := by
  obtain ⟨i,j,v,u,g⟩ := h.regular_double hz
  obtain ⟨_,f⟩ := h.B_some
  have hi := h.active.ge g.first.active
  have hj := h.active.ge g.second.active
  rcases h.double_groups g f with h'|h'
  · exact ⟨_,_,_,f.same hi h',hj,g.sep,g.diff,h.double_pos g,h.double_support g⟩
  exact ⟨_,_,_,f.same hj h',hi,g.sep.symm,g.diff,h.double_pos g,by
    rw [Finset.union_comm]; exact h.double_support g⟩


end SixCut

end
end OctonionRank.RankTwenty
