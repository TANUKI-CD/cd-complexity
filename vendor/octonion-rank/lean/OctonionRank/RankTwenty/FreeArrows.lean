module

public import OctonionRank.RankTwenty.FreeIncidence

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


namespace FreePlane
variable [IsAlgClosed F] (h : FreePlane a b c x z y I i)
include h


local notation "J" => I.erase i
local notation "W₀" => cutRow a (prevKernel x) i

theorem trim_flat (hG : G ⊆ flat a I y) (hi : i ∈ G) (hr : projDim a (prevKernel x) G ≤ 2) :
    G.card + 5 ≤ (flat a I y).card := by
  obtain ⟨δ,m⟩ := h.plane
  have hc := projDim_insert (h.four.A_full.ge h.free.1) G
  rw [Finset.insert_eq_of_mem hi] at hc
  have hd : 2 ≤ finrank F ↥(W₀ ⊓ (evaluate a G).ker) := by
    have := projDim_add a W₀ G
    have := h.flag.dim
    omega
  obtain ⟨p,hp,hp'⟩ := away_line hd h.pointY.1
  obtain ⟨u,hu,hf⟩ := fit_exists m.mem hp.1
  have hl := h.core_sub ((h.core_map m).le (hf.short hu))
  have hnu : u ∉ Submodule.span F {x} := by
    intro he
    exact hp' ((m.line h.flag.dim).le ⟨hp.1,hf.ker.mp
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h.silent he)⟩)
  have hs : supp b u ∩ I ⊆ flat a I y \ (G.erase i) := by
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨hl hj,fun he => ?_⟩
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp he
    obtain ⟨hb,hI⟩ := Finset.mem_inter.mp hj
    apply mem_supp.mp hb
    rw [fits_iff.mp hf j (Finset.mem_erase.mpr ⟨hne,hI⟩),
      mem_evaluate_ker.mp hp.2 _ hj',mul_zero]
  have := (h.long hu hnu).trans (Finset.card_le_card hs)
  have hh := Finset.card_sdiff_add_card_eq_card ((Finset.erase_subset i G).trans hG)
  rw [Finset.card_erase_of_mem hi] at hh
  omega

variable (g : FreePlane a b c x v w I j) (hne : i ≠ j)
include g hne


theorem meet_at (hi : i ∈ flat a I w) :
    (flat a I y ∩ flat a I w).card + 5 ≤ (flat a I y).card :=
  h.trim_flat Finset.inter_subset_left (Finset.mem_inter.mpr ⟨h.own,hi⟩)
    (two_flat_rank h.baseY.1 h.pointY.1 g.baseY.1 (h.apart g hne)
      (prev_dim h.flag.first) (Finset.Subset.refl _))

theorem no_mutual (hi : i ∈ flat a I w) (hj : j ∈ flat a I y) : False := by
  have hp := span_pair_pencil (next_singular h.flag.first.1) h.mark.mem h.mark.ne
    g.mark.mem (h.four.mark_apart h.free.1 g.free.1 hne h.mark g.mark)
  obtain ⟨u,hu,hn⟩ := away_line hp.prev.dim.ge h.flag.first.1
  have h₁ : u ∈ coreB y z := by
    refine ⟨commonP_le (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) hu,
      mem_next.mpr (hp.incident (mem_N_iff.mpr (sup_le ?_ ?_)) hu)⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (mem_prev.mpr (mem_next.mp (h.flag.right h.baseY)))
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (mem_prev.mpr ((g.mark.test y h.baseY.1).mpr (mem_flat.mp hj).2))
  have h₂ : u ∈ coreB w v := by
    refine ⟨commonP_le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) hu,
      mem_next.mpr (hp.incident (mem_N_iff.mpr (sup_le ?_ ?_)) hu)⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (mem_prev.mpr ((h.mark.test w g.baseY.1).mpr (mem_flat.mp hi).2))
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (mem_prev.mpr (mem_next.mp (g.flag.right g.baseY)))
  have := (h.long h₁.1 hn).trans ((Finset.card_le_card (Finset.subset_inter
    (h.core_sub h₁) (g.core_sub h₂))).trans (h.meet g hne))
  omega


end FreePlane

end
end OctonionRank.RankTwenty
