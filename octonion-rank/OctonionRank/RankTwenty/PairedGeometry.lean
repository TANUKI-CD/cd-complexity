module

public import OctonionRank.RankTwenty.FreePlane

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem two_flat_rank (hu : u ∈ P) (hn : u ≠ 0) (hv : v ∈ P)
    (hn' : v ∉ Submodule.span F {u}) (hd : finrank F P = 4)
    (hh : H ⊆ flat a I u ∩ flat a I v) : projDim a P H ≤ 2 := by
  have hu' : u ∈ P ⊓ (evaluate a H).ker := ⟨hu,mem_evaluate_ker.mpr fun _ hk =>
    (mem_flat.mp (Finset.mem_inter.mp (hh hk)).1).2⟩
  have hv' : v ∈ P ⊓ (evaluate a H).ker := ⟨hv,mem_evaluate_ker.mpr fun _ hk =>
    (mem_flat.mp (Finset.mem_inter.mp (hh hk)).2).2⟩
  have := two_span_le hu' hn hv' hn' le_rfl
  have := projDim_add a P H
  omega

theorem subrank_kernel (hh : H ⊆ G) (hr : projDim a P G ≤ projDim a P H) :
    P ⊓ (evaluate a H).ker = P ⊓ (evaluate a G).ker := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (inf_le_inf_left _ (ker_mono _ hh))
  have := projDim_add a P G
  have := projDim_add a P H
  omega

theorem eval_flat (hh : H ⊆ flat a I u) : u ∈ (evaluate a H).ker :=
  mem_evaluate_ker.mpr fun _ hi => (mem_flat.mp (hh hi)).2

theorem flat_eval (hg : G ⊆ I) (hu : u ∈ (evaluate a G).ker) : G ⊆ flat a I u :=
  fun _ hi => mem_flat.mpr ⟨hg hi,mem_evaluate_ker.mp hu _ hi⟩

namespace Four
variable (h : Four a b c x I)
include h

variable [IsAlgClosed F]


theorem paired_close (e : Paired a c x I G) (hw : w ∈ prevKernel x)
    (hg : 2 ≤ (G ∩ flat a I w).card) : G ⊆ flat a I w := by
  have hr := h.A_pair (Finset.inter_subset_left.trans e.sub :
    G ∩ flat a I w ⊆ I)
  have he := subrank_kernel (H := G ∩ flat a I w) Finset.inter_subset_left
    (e.rankA.trans (by omega))
  exact flat_eval e.sub (he.le ⟨hw,eval_flat Finset.inter_subset_right⟩).2

theorem paired_unique (e : Paired a c x I G) (f : Paired a c x I H)
    (hh : 2 ≤ (G ∩ H).card) : G = H := by
  have hr := h.A_pair (show G ∩ H ⊆ I from Finset.inter_subset_left.trans e.sub)
  have he := subrank_kernel (H := G ∩ H) Finset.inter_subset_left (e.rankA.trans (by omega))
  have hf := subrank_kernel (H := G ∩ H) Finset.inter_subset_right (f.rankA.trans (by omega))
  have h₁ : projDim a (prevKernel x) (G ∪ H) ≤ 2 := by
    refine le_trans (projDim_of_cut_eq ?_) e.rankA
    rw [ker_union]
    exact le_inf inf_le_right ((he.symm.trans hf).le.trans inf_le_right)
  have h₂ := h.A_line (Finset.union_subset e.sub f.sub) h₁
  exact (Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := G) (s₂ := H))
    (h₂.trans e.card.ge)).trans (Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (h₂.trans f.card.ge)).symm

end Four

end
end OctonionRank.RankTwenty
