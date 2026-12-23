module

public import OctonionRank.RankTwenty.SixSecants

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


/-- With three dimensions of evaluations, a rank-two pivot leaves
just one new direction for the other pivot. The extra vector is
supported on that direction, away from the rank-two block. -/
theorem two_pivot_extra (p : PivotsOn a b W P s 2) (hs : used a W = s)
    {m n : Fin 2} (hmn : m ≠ n)
    (h₁ : finrank F P ≤ finrank F (shortened b P s (lanes s (p.d m))) + 1)
    (h₂ : 3 ≤ projDim a W (lanes s (p.d n) ∪ lanes s (p.d m)))
    (h₃ : projDim a W (lanes s (p.d m)) ≤ 2) :
    (∃ w ∈ W ⊓ (evaluate a (lanes s (p.d m))).ker, a (p.p n) w ≠ 0) ∧
    ∃ v ∈ shortened b P s (group a W (p.p n)), b (p.p n) v ≠ 0 := by
  let G := lanes s (p.d m)
  let H := lanes s (p.d n)
  have hd : projDim a W (H \ G) ≤ 1 := by
    have hl : shortened b P s G ≤ P ⊓ (evaluate b (H \ G)).ker :=
      le_inf (short_le _ _ _ _)
        (short_kernel (Finset.sdiff_subset.trans (lanes_sub _ _)) Finset.sdiff_disjoint)
    have hh := (match_subrank (p.mem n) (show H \ G ⊆ H from Finset.sdiff_subset)).trans
      (projDim_mono _ (short_le _ _ _ _) _)
    have := projDim_add b P (H \ G)
    have := Submodule.finrank_mono hl
    change finrank F P ≤ finrank F (shortened b P s G) + 1 at h₁
    exact hh.trans (by omega)
  have hp : (p.p n : Labels) ∈ H \ G := Finset.mem_sdiff.mpr ⟨p.p_in n,p.p_notin hmn.symm⟩
  have hc : H \ G ⊆ group a W (p.p n) :=
    rank_one_in_group ((Finset.sdiff_subset.trans (lanes_sub _ _)).trans hs.ge) hp hd
  have hw : ∃ w ∈ W ⊓ (evaluate a G).ker, a (p.p n) w ≠ 0 := by
    by_contra! hm
    have hr : projDim a W (H ∪ G) ≤ projDim a W G := by
      apply projDim_of_cut_eq
      intro w hw
      refine mem_evaluate_ker.mpr fun k hk => ?_
      by_cases hg : k ∈ G
      · exact mem_evaluate_ker.mp hw.2 k hg
      exact group_kill hw.1 (hm w hw)
        (hc (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hk).resolve_right hg,hg⟩))
    exact (by decide : ¬3 ≤ (2 : ℕ)) (h₂.trans (hr.trans h₃))
  obtain ⟨w,hw',hn⟩ := hw
  obtain ⟨v,hv,hf⟩ := fit_exists (p.mem n) hw'.1
  refine ⟨⟨w,hw',hn⟩,v,mem_short.mpr ⟨hv,fun k hk hn' => ?_⟩,?_⟩
  · by_cases hg : k ∈ G
    · rw [fits_iff.mp hf k hk,mem_evaluate_ker.mp hw'.2 k hg,mul_zero]
    exact (mem_short.mp (hf.short hv)).2 k hk
      (fun hk' => hn' (hc (Finset.mem_sdiff.mpr ⟨hk',hg⟩)))
  rw [hf (p.p n)]
  exact mul_ne_zero (lanes_mem.mp (p.p_in n)) hn

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


omit [Infinite F] in
theorem B_small_pivot (p : PivotsOn a b W (prevKernel z) s 2) (m : Fin 2)
    (hm : projDim a W (lanes s (p.d m)) ≤ 1) : SupportedB a b W z s (p.p m) := by
  apply h.B_support (h.active.ge (p.p m).property)
  have hs := rank_one_in_group ((lanes_sub s (p.d m)).trans h.active.ge) (p.p_in m) hm
  have hl := p.selected_dim (group a W (p.p m)) {m} (fun i hi => by
    rw [Finset.mem_singleton.mp hi]; exact hs)
  rwa [Finset.card_singleton] at hl

omit [Infinite F] in
theorem B_extra (p : PivotsOn a b W (prevKernel z) s 2) {m n : Fin 2}
    (hmn : m ≠ n) (hm : projDim a W (lanes s (p.d m)) = 2) :
    SupportedB a b W z s (p.p n) ∧
    ∃ w ∈ W ⊓ (evaluate a (lanes s (p.d m))).ker, a (p.p n) w ≠ 0 := by
  have hh := h.flag.B_short_exact h.six.law h.active.le h.silent (p.mem m)
  have := p.add_lane (p.p_notin hmn.symm)
  have := h.flag.B_short_upper h.six.law h.active.le (lanes s (p.d n) ∪ lanes s (p.d m))
  obtain ⟨hw,v,hv,hn⟩ := two_pivot_extra p h.active hmn
    (by rw [prev_dim h.flag.last,hh,hm]) (by omega) hm.le
  exact ⟨h.B_support (h.active.ge (p.p n).property)
    (projDim_pos.mpr ⟨_,(p.p n).property,mem_used.mpr ⟨_,hv,hn⟩⟩),hw⟩

theorem B_shape :
    (∃ i j, SupportedB a b W z s i ∧ SupportedB a b W z s j ∧
      Disjoint (group a W i) (group a W j)) ∨
    (∃ i, SupportedB a b W z s i ∧ ∃ d ∈ multiplierSpace a b W (prevKernel z) s,
      projDim a W (lanes s d) = 2 ∧ ∃ w ∈ W ⊓ (evaluate a (lanes s d)).ker, a i w ≠ 0) := by
  have ht := h.B_at_least_two
  rw [← h.active] at ht
  obtain ⟨p⟩ := pick_on ht
  rw [h.active] at p
  by_cases hh : ∀ m, projDim a W (lanes s (p.d m)) ≤ 1
  · left
    refine ⟨_,_,h.B_small_pivot p 0 (hh _),h.B_small_pivot p 1 (hh _),
      (group_dichotomy _ _ _ _).resolve_left ?_⟩
    intro he
    have hl := p.selected_dim (group a W (p.p 1)) Finset.univ (fun m _ => by
      have hs := rank_one_in_group ((lanes_sub s (p.d m)).trans h.active.ge) (p.p_in m) (hh m)
      fin_cases m
      · exact hs.trans he.le
      exact hs)
    rw [Finset.card_univ,Fintype.card_fin] at hl
    have hu := hl.trans (h.flag.B_short_rank h.six.law h.active.le h.silent _)
    rw [group_one_rank (h.active.ge (p.p 1).property)] at hu
    omega
  right
  push Not at hh
  obtain ⟨m,hm⟩ := hh
  obtain ⟨n,hmn⟩ : ∃ n : Fin 2, m ≠ n := by fin_cases m <;> decide
  have h₂ : projDim a W (lanes s (p.d m)) = 2 := by
    have hh := p.first_dim m
    change projDim a W _ + 2 ≤ projDim b (prevKernel z) _ + 1 at hh
    have := h.Bdim
    omega
  obtain ⟨g,hw⟩ := h.B_extra p hmn h₂
  exact ⟨_,g,_,p.mem m,h₂,hw⟩

theorem B_some : ∃ i, SupportedB a b W z s i := by
  rcases h.B_shape with ⟨i,_,g,_⟩|⟨i,g,_⟩ <;> exact ⟨i,g⟩


end SixCut

end
end OctonionRank.RankTwenty
