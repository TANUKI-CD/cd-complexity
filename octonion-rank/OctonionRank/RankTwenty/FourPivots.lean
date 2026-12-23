module

public import OctonionRank.RankTwenty.FourGroups

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem pivot_single {n : ℕ} (p : PivotsOn a c W (nextKernel x) s n) {k : Fin n}
    (hs : used a W = s) (hr : projDim a W (lanes s (p.d k)) ≤ 1) :
    ∃ v, SingleC a c W x s (p.p k) v ∧ ∀ j, j ≠ k → c (p.p j) v = 0 := by
  have hh := rank_one_in_group ((lanes_sub _ _).trans hs.ge) (p.p_in k) hr
  obtain ⟨w,hw,ha⟩ := mem_used.mp (hs.ge (p.p k).property)
  obtain ⟨v,hv,hf⟩ := fit_exists (p.mem k) hw
  exact ⟨v,⟨(p.p k).property,short_mono _ _ _ hh (hf.short hv),
    by rw [hf (p.p k)]; exact mul_ne_zero (lanes_mem.mp (p.p_in k)) ha⟩,
    fun j hj => (mem_short.mp (hf.short hv)).2 _ (p.p j).property (p.p_notin hj)⟩

namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h

omit [IsAlgClosed F] in
theorem C_lane_small (p : PivotsOn a c W (nextKernel x) s 3) (j : Fin 3) :
    projDim a W (lanes s (p.d j)) ≤ 2 := by
  have hh := p.first_dim j
  change projDim a W _ + 3 ≤ projDim c _ _ + 1 at hh
  have := projDim_le_dim c (nextKernel x) s
  have := next_dim h.flag.first
  omega

theorem C_lane_extra (p : PivotsOn a c W (nextKernel x) s 3) {i j l : Fin 3}
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hi : projDim a W (lanes s (p.d i)) = 2) :
    Disjoint (group a W (p.p j)) (lanes s (p.d i)) ∧
    ∃ v, SingleC a c W x s (p.p j) v ∧ c (p.p l) v = 0 := by
  let G := lanes s (p.d i)
  let H := lanes s (p.d j)
  have hd := pivot_rank_diff p (next_dim h.flag.first) hli hlj hi
  have hp : (p.p j : Labels) ∈ H \ G :=
    Finset.mem_sdiff.mpr ⟨p.p_in j,p.p_notin hij.symm⟩
  have hc : H \ G ⊆ group a W (p.p j) :=
    rank_one_in_group ((Finset.sdiff_subset.trans (lanes_sub _ _)).trans h.active.ge) hp hd
  have hh : 3 ≤ finrank F (shortened c (nextKernel x) s (H ∪ G)) := by
    have h₁ : 2 ≤ finrank F (shortened c (nextKernel x) s G) :=
      hi.ge.trans ((match_short_rank (p.mem i)).trans (projDim_le_dim _ _ _))
    exact (Nat.add_le_add_right h₁ 1).trans (p.add_lane (p.p_notin hij.symm))
  have hw : ∃ w ∈ W ⊓ (evaluate a G).ker, a (p.p j) w ≠ 0 := by
    by_contra! hm
    have hr : projDim a W (H ∪ G) ≤ projDim a W G := by
      apply projDim_of_cut_eq
      intro w hw
      refine mem_evaluate_ker.mpr fun k hk => ?_
      by_cases hg : k ∈ G
      · exact mem_evaluate_ker.mp hw.2 k hg
      exact group_kill hw.1 (hm w hw)
        (hc (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hk).resolve_right hg,hg⟩))
    have := h.C_line_small (G := H ∪ G) (Finset.union_subset (lanes_sub _ _) (lanes_sub _ _)) (hr.trans hi.le)
    omega
  obtain ⟨w,hw,hn⟩ := hw
  obtain ⟨v,hv,hf⟩ := fit_exists (p.mem j) hw.1
  refine ⟨group_off hw.1 hw.2 hn,v,
    ⟨(p.p j).property,?_,?_⟩,?_⟩
  · apply mem_short.mpr
    refine ⟨hv,fun k hk hn' => ?_⟩
    by_cases hg : k ∈ G
    · rw [fits_iff.mp hf k hk,mem_evaluate_ker.mp hw.2 k hg,mul_zero]
    exact (mem_short.mp (hf.short hv)).2 k hk
      (fun hk' => hn' (hc (Finset.mem_sdiff.mpr ⟨hk',hg⟩)))
  · rw [hf (p.p j)]
    exact mul_ne_zero (lanes_mem.mp (p.p_in j)) hn
  · exact (mem_short.mp (hf.short hv)).2 _ (p.p l).property (p.p_notin hlj)


theorem unique_group (hi : i ∈ used a W) (h₁ : SingleC a c W x s i v)
    (h₂ : SingleC a c W x s j u) (he : c i u = 0) :
    group a W i ≠ group a W j := by
  intro hg
  have hh := SixCut.two_singles h₁ h₂ he
  rw [← hg,Finset.union_idempotent] at hh
  have hl := h.C_group_small hi
  unfold liftC at hl
  omega

theorem two_singles (ht : 3 ≤ matchDim a c W (nextKernel x) s) :
    ∃ i j v u, SingleC a c W x s i v ∧ SingleC a c W x s j u ∧ group a W i ≠ group a W j := by
  obtain ⟨p⟩ : Nonempty (PivotsOn a c W (nextKernel x) s 3) := by
    rw [← h.active] at ht ⊢
    exact pick_on ht
  by_cases hh : ∀ k, projDim a W (lanes s (p.d k)) ≤ 1
  · obtain ⟨v,hv,_⟩ := pivot_single p h.active (hh 0)
    obtain ⟨u,hu,he⟩ := pivot_single p h.active (hh 1)
    exact ⟨_,_,v,u,hv,hu,h.unique_group (h.active.ge hv.active) hv hu (he 0 (by decide))⟩
  push Not at hh
  obtain ⟨k,hk⟩ := hh
  have he := le_antisymm (h.C_lane_small p k) (show 2 ≤ _ from hk)
  obtain ⟨j,l,hkj,hkl,hjl⟩ := three_away k
  obtain ⟨_,v,hv,_⟩ := h.C_lane_extra p hkj hkl.symm hjl.symm he
  obtain ⟨_,u,hu,hh⟩ := h.C_lane_extra p hkl hkj.symm hjl he
  exact ⟨_,_,v,u,hv,hu,h.unique_group (h.active.ge hv.active) hv hu hh⟩

end FourCut

end
end OctonionRank.RankTwenty
