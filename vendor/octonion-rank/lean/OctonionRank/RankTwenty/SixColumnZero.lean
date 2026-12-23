module

public import OctonionRank.RankTwenty.SixColumns

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {g : Vec 8 F} {l : Fin 3 → Labels} {r t m : Fin 3 → Vec 8 F} {d : s → F}

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

theorem overlap_two (hw : w ∈ W) (hu : u ∈ tangent x)
    (hn : zorn w u ≠ 0) : 2 ≤ (supp a w ∩ supp b u).card := by
  obtain ⟨i,ha,hb⟩ := intersect_supp (fun hdis => hn (h.six.law.disjoint hdis))
  have hi := supp_subset hw (mem_supp.mpr ha)
  obtain ⟨v,hv,hc⟩ := mem_used.mp (h.Z_full.ge (h.active.le hi))
  have he := pair_vanish h.flag.first (h.flag.left hw) (h.right hv) hu
  rw [h.six.law.on_support] at he
  obtain ⟨j,hj,hji,hb',_⟩ := weighted_two (fun l => mem_supp.mp l.property)
    he (mem_supp.mpr ha) hb hc
  exact subset_two (Finset.mem_inter.mpr ⟨hj,mem_supp.mpr hb'⟩)
    (Finset.mem_inter.mpr ⟨mem_supp.mpr ha,mem_supp.mpr hb⟩) hji

variable (e : CThree a c W Z x s l r t) (f : BValues a b z s d r m)
include e f

theorem column_central (hg : zornPolar z g = 1) (hy : zornPolar x y = 1)
    {k : Fin 3} (hz : cDiag r t y k = 0) : m k ∈ Submodule.span F {x} := by
  have htk := h.C_central e (i := k) ((h.flag.q_zero hy (e.single k).mem.1
    (e.basis.mem k)).mp hz)
  have hn (i : Fin 3) (hik : i ≠ k) : cDiag r t y i ≠ 0 := by
    intro hh
    have hti := h.C_central e (i := i) ((h.flag.q_zero hy (e.single i).mem.1
      (e.basis.mem i)).mp hh)
    exact h.C_not_central e hik (Submodule.sub_mem _ hti htk)
  have he (i : Fin 3) : bEntry r m g i k = 0 := by
    by_cases hi : k = i
    · subst i
      exact h.entry_diag e f hg k
    obtain ⟨j,hj,hij⟩ : ∃ j, k ≠ j ∧ i ≠ j := by
      obtain ⟨j,l,hj,hl,hjl⟩ := three_away k
      by_cases h' : i = j
      · exact ⟨l,hl,h' ▸ hjl⟩
      exact ⟨j,hj,h'⟩
    exact (mul_eq_zero.mp (h.entry_mul e f hg hy hi hj hij)).resolve_right (hn j hj.symm)
  rw [← h.flag.lineB,mem_N_iff]
  apply e.basis.contains
  intro i
  exact (h.flag.p_zero hg (f.mem _) (e.basis.mem i)).mp (he i)

theorem entry_zero (hg : zornPolar z g = 1) (i j : Fin 3) : bEntry r m g j i = 0 := by
  by_cases hh : i = j
  · subst j
    exact h.entry_diag e f hg i
  obtain ⟨k,hik,hjk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
    obtain ⟨k,l,hk,hl,hkl⟩ := three_away i
    by_cases h' : j = k
    · exact ⟨l,hl,h' ▸ hkl⟩
    exact ⟨k,hk,h'⟩
  by_contra hn
  obtain ⟨y,hy⟩ := exists_polar_eq_one h.flag.first.1
  have hk := h.column_central e f hg hy
    ((mul_eq_zero.mp (h.entry_mul e f hg hy hh hik hjk)).resolve_left hn)
  have hker : m k ∈ (evaluate b s).ker := (Submodule.span_singleton_le_iff_mem _ _).mpr h.silent hk
  have h₂ := h.overlap_two (e.basis.mem j)
    ((prev_singular h.flag.last.1).tangent (mem_prev.mpr h.flag.product) (f.mem i))
    (fun he => hn ((h.flag.p_zero hg (f.mem i) (e.basis.mem j)).mpr he))
  let G := group a W (l i) ∪ group a W (l j)
  let H := supp a (r j) ∩ supp b (m i)
  let R := s \ supp a (r k)
  have hG : G ⊆ R := by
    intro n h₁
    refine Finset.mem_sdiff.mpr ⟨h.active.le
      (Finset.union_subset (group_sub _ _ _) (group_sub _ _ _) h₁),notMem_supp.mpr ?_⟩
    rcases Finset.mem_union.mp h₁ with hi|hj
    · exact group_kill (e.basis.mem _) (e.basis.off hik) hi
    exact group_kill (e.basis.mem _) (e.basis.off hjk) hj
  have hH : H ⊆ R \ G := by
    intro n h₁
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp h₁
    have hs := h.active.le (supp_subset (e.basis.mem j) ha)
    have hb' := mem_supp.mp hb
    rw [fits_iff.mp (f.fit i) n hs] at hb'
    obtain ⟨hn',ha'⟩ := mul_ne_zero_iff.mp hb'
    have hz := mem_evaluate_ker.mp hker n hs
    rw [fits_iff.mp (f.fit k) n hs] at hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hs,
      notMem_supp.mpr ((mul_eq_zero.mp hz).resolve_left hn')⟩,?_⟩
    intro hm
    rcases Finset.mem_union.mp hm with hi|hj
    · exact mem_supp.mp ha (group_kill (e.basis.mem _) (e.basis.off hh) hi)
    exact ha' (group_kill (e.basis.mem _) (e.basis.off (Ne.symm hh)) hj)
  have hR : R.card ≤ 7 := by
    have := Finset.card_sdiff_add_card_eq_card ((supp_subset (a := a) (e.basis.mem k)).trans h.active.le)
    have := h.thirteen
    have := h.pair.lowA _ ⟨e.basis.ne k,h.flag.sing _ (e.basis.mem k)⟩
    unfold R
    omega
  have h₆ : 6 ≤ G.card := h.C_pair_group e hh
  have := Finset.card_sdiff_add_card_eq_card hG
  have h₇ : 2 ≤ H.card := h₂
  have := Finset.card_le_card hH
  omega

omit f in
theorem no_C_three : False := by
  obtain ⟨d,hd,hn⟩ := exists_nonzero_of_dim h.B_positive
  choose m hm hf using fun i => fit_exists hd (e.basis.mem i)
  have ff : BValues a b z s d r m := ⟨hm,hf⟩
  obtain ⟨g,hg⟩ := exists_polar_eq_one h.flag.last.1
  have hx (i : Fin 3) : m i ∈ (evaluate b s).ker := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr h.silent
    rw [← h.flag.lineB,mem_N_iff]
    apply e.basis.contains
    exact fun j => (h.flag.p_zero hg (hm i) (e.basis.mem j)).mp (h.entry_zero e ff hg i j)
  apply hn
  funext k
  obtain ⟨j,hj⟩ := e.basis.value_ne (h.active.ge k.property)
  exact (mul_eq_zero.mp (((hf j) k).symm.trans
    (mem_evaluate_ker.mp (hx j) k k.property))).resolve_right hj

omit e f in
theorem C_at_most_two : matchDim a c W (nextKernel x) s ≤ 2 := by
  by_contra! hn
  obtain ⟨_,_,_,e⟩ := h.C_three hn
  exact h.no_C_three e

omit e f in
theorem B_at_least_two : 2 ≤ matchDim a b W (prevKernel z) s := by
  have := h.four_matches
  have := h.C_at_most_two
  omega

end SixCut

end
end OctonionRank.RankTwenty
