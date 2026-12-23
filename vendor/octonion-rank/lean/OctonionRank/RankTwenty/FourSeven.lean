module

public import OctonionRank.RankTwenty.PencilGrowth

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

namespace Four
variable (h : Four a b c x I)
include h

variable [IsAlgClosed F]


theorem C_step {n : ℕ} (ha : ∀ w ∈ prevKernel x, w ≠ 0 → n ≤ (supp a w).card)
    (hc : ∀ z ∈ nextKernel x, z ≠ 0 → n ≤ (supp c z).card)
    (hn : n ≤ 7) (hw : W ≤ nextKernel x) (hd : 2 ≤ finrank F W) :
    n + 4 ≤ (used c W).card := by
  obtain ⟨N,hN,hN'⟩ := choose_space W hd
  have hl := hN.trans hw
  have hp : Pencil N := ⟨(next_singular h.base.1).restrict hl,hN'⟩
  let s := used c N
  suffices n + 4 ≤ s.card from this.trans (Finset.card_le_card (used_mono hN))
  by_contra! hh
  have hi : s ⊆ I := (used_mono hl).trans h.C_sub
  have hg (G) (hG : G ∈ groups c N) : G.card ≤ 3 := by
    obtain ⟨z,hz,hz',he⟩ := hp.group_root hG
    have ht := hc _ (hl hz) hz'.1
    rw [he] at ht
    have := Finset.card_sdiff_add_card_eq_card (groups_sub hG)
    unfold s at hh
    omega
  have h₀ : 8 ≤ s.card := h.law.rot.rot.weight_two hp.dim.ge
  have h₁ : 3 ≤ projDim a (prevKernel x) s := by
    by_contra! h'
    have := h.law.four_line_bound (prev_dim h.base) h.A_full hi (by omega)
    have := h.card
    omega
  have h₂ : s.card ≤ 11 := by omega
  have := h.growth (s := s) hp hl rfl h₂ hg
  have h₃ : projDim a (prevKernel x) s < 4 := by omega
  have hd' := projDim_add a (prevKernel x) s
  rw [prev_dim h.base] at hd'
  obtain ⟨w,hw',hn'⟩ := exists_nonzero_of_dim (W := prevKernel x ⊓ (evaluate a s).ker) (by omega)
  have := ha _ hw'.1 hn'
  have := disjoint_card (h.A_supp hw'.1) hi (supp_disjoint.mpr hw'.2)
  have := h.card
  omega

theorem C_rank_two {n : ℕ} (hg : G ⊆ I) (hr : projDim c (nextKernel x) G ≤ 2)
    (hw : ∀ W ≤ nextKernel x, 2 ≤ finrank F W → n ≤ (used c W).card) :
    G.card + n ≤ 15 := by
  rw [← h.card]
  refine projDim_bound h.C_full hg (hw _ inf_le_left ?_)
  have := projDim_add c (nextKernel x) G
  have := next_dim h.base
  omega

theorem C_five_line (hg : G ⊆ I) (hr : projDim c (nextKernel x) G ≤ 2) : G.card ≤ 5 := by
  have := h.C_rank_two (n := 10) hg hr fun _ => h.C_step (fun _ => h.A_six) (fun _ => h.C_six) (by decide)
  omega

theorem A_five_line (hg : G ⊆ I) (hr : projDim a (prevKernel x) G ≤ 2) : G.card ≤ 5 := by
  apply h.reverse.C_five_line hg
  rwa [← h.reverse.Cdef,conjugate_cut,h.Adef,conjugate_proj]

theorem C_seven (hv : v ∈ nextKernel x) (hn : v ≠ 0) : 7 ≤ (supp c v).card := by
  have hh := h.C_six hv hn
  by_contra! hl
  have hr := (h.law.rot.rot.six_ranks h.two ⟨hn,next_singular h.base.1 _ hv⟩ (by omega)).2
  have hu := h.whole.H_point hv (Finset.inter_eq_left.mpr (h.C_supp hv))
  have hk := Submodule.finrank_mono (show tangent x ⊓ (evaluate b (supp c v)).ker ≤
    (evaluate b (supp c v)).ker from inf_le_right)
  have := localRank_add8 b (supp c v)
  have := projDim_add b (tangent x) (supp c v)
  have := tangent_dim h.base.1
  have := h.A_five_line (h.C_supp hv) (by omega)
  omega

theorem A_seven (hw : w ∈ prevKernel x) (hn : w ≠ 0) : 7 ≤ (supp a w).card := by
  have hh := h.reverse.C_seven (conj_mem_next.mpr hw) (conjEquiv.map_ne_zero_iff.mpr hn)
  rwa [supp_pull,conj_twice] at hh

end Four

end
end OctonionRank.RankTwenty
