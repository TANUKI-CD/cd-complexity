module

public import OctonionRank.RankTwenty.TwelveTotal

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem rank_one_in_group (hG : G ⊆ used a W) (hi : i ∈ G)
    (hr : projDim a W G ≤ 1) : G ⊆ group a W i := by
  intro j hj
  exact group_of_kernel (hG hi) (hG hj) fun _ hw hz =>
    mem_evaluate_ker.mp (projDim_one_kill hi (hG hi) hr hw hz) j hj

theorem short_kernel (hs : G ⊆ s) (h : Disjoint G H) :
    shortened c P s H ≤ (evaluate c G).ker := by
  intro u hu
  exact mem_evaluate_ker.mpr fun l hl =>
    (mem_short.mp hu).2 l (hs hl) (Finset.disjoint_left.mp h hl)

theorem pivot_rank_diff (p : PivotsOn a c W P s 3)
    (hd : finrank F P = 4) {i j l : Fin 3} (hli : l ≠ i) (hlj : l ≠ j)
    (hi : projDim a W (lanes s (p.d i)) = 2) :
    projDim a W (lanes s (p.d j) \ lanes s (p.d i)) ≤ 1 := by
  let G := lanes s (p.d i)
  let H := lanes s (p.d j)
  let V := shortened c P s (H ∪ G)
  let L := shortened c P s G
  have hlt : finrank F V ≤ 3 := by
    have hh := p.add_lane (G := H ∪ G) (j := l) (fun h =>
      (Finset.mem_union.mp h).elim (p.p_notin hlj) (p.p_notin hli))
    have he := Submodule.finrank_mono (short_le c P s (lanes s (p.d l) ∪ (H ∪ G)))
    change finrank F V + 1 ≤ _ at hh
    omega
  have hl : 2 ≤ finrank F L := hi.ge.trans
    ((match_short_rank (p.mem i)).trans (projDim_le_dim _ _ _))
  have hk : L ≤ V ⊓ (evaluate c (H \ G)).ker :=
    le_inf (short_mono _ _ _ Finset.subset_union_right)
      (short_kernel (Finset.sdiff_subset.trans (lanes_sub _ _)) Finset.sdiff_disjoint)
  have hb := match_subrank (p.mem j) (show H \ G ⊆ H from Finset.sdiff_subset)
  have hu := hb.trans (projDim_mono c
    (show shortened c P s H ≤ V from short_mono _ _ _ Finset.subset_union_left) _)
  have := projDim_add c V (H \ G)
  have := Submodule.finrank_mono hk
  exact hu.trans (by omega)

theorem group_off (hw : w ∈ W) (he : w ∈ (evaluate a G).ker)
    (hn : a i w ≠ 0) : Disjoint (group a W i) G := by
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  exact mem_supp.mp (group_subset_supp hw (mem_supp.mpr hn) hj)
    (mem_evaluate_ker.mp he j hj')

structure SingleC (a c : Factors F) (W : Space F) (x : Vec 8 F) (s : LabelSet) (i : Labels)
    (v : Vec 8 F) : Prop where
  active : i ∈ s
  mem : v ∈ liftC a c W x s i
  nonzero : c i v ≠ 0

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

omit [Infinite F] in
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
    have := h.C_line_small (hr.trans hi.le)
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

end SixCut

end
end OctonionRank.RankTwenty
