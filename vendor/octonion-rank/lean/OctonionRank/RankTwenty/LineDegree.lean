module

public import OctonionRank.RankTwenty.PrimitiveLine

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

open Polynomial
variable {A : I → F[X]} {n : ℕ}

namespace SilentFour
variable [Infinite F] (h : SilentFour a b c x I)
include h


variable (h₂ : (2 : F) ≠ 0) (g : CutLine a b x p q I) (e : PrimitiveLine a b x p q I A n)
include h₂ g e

theorem line_lead :
    atCoeff A n ∈ multiplierSpace a b (sectionAt x q) (prevKernel q) I :=
  g.flag_inf.change_B h.law h₂ (h.cut_active g.top) (e.line.top_match g e.bound)

theorem line_positive : 0 < n := by
  by_contra! he
  have he' := Nat.eq_zero_of_le_zero he
  have hd := h.line_lead h₂ g e
  have hm := h.on_line_values h₂ g e.line 0
  rw [e.at_zero_degree he',zero_smul,add_zero] at hm
  let V := sectionAt x q ⊓ sectionAt x p
  let U := prevKernel q ⊓ prevKernel p
  have hM : atCoeff A n ∈ multiplierSpace a b V U I := by
    apply fits_choose
    intro w hw
    obtain ⟨v,hv,hf⟩ := fit_exists hd hw.1
    exact ⟨v,⟨hv,g.flag_zero.match_B h.law h₂ (h.moving_active g.at_zero) hm hw.2 hf⟩,hf⟩
  have hU : finrank F U = 2 := by
    unfold U
    rw [two_prev]
    exact (span_pair_pencil (next_singular h.base.1) g.top.incident g.top.tip.1
      g.at_zero.inc g.not_span).prev.dim
  have hV : 2 ≤ finrank F V := by
    have hh := dim_inf_in g.flag_inf.left g.flag_zero.left
    rw [g.flag_inf.dim,g.flag_zero.dim,prev_dim h.base] at hh
    unfold V
    omega
  have hs := (match_short_rank hM).trans (projDim_mono b (short_le _ _ _ _) _)
  have hu := projDim_add b U I
  have h₁ := dim_pos_mem (show x ∈ U ⊓ (evaluate b I).ker from
    ⟨⟨g.top.incident,g.at_zero.inc⟩,h.kerB.ge (Submodule.mem_span_singleton_self _)⟩) h.base.1
  have h₂' := projDim_add a (sectionAt x q) (lanes I (atCoeff A n))
  rw [h.cutB_full g.top hd e.top_ne,g.top.dim] at h₂'
  have h₃ := projDim_add a V (lanes I (atCoeff A n))
  have h₄ := Submodule.finrank_mono (inf_le_inf
    (show V ≤ sectionAt x q from inf_le_left) (le_refl (evaluate a (lanes I (atCoeff A n))).ker))
  omega

theorem line_degree (k : I) (hk : (k : Labels) ∈ tangentLabels b x I) :
    (A k).natDegree = n ∧ A k ≠ 0 := by
  have hm := h.full_cut_live g.top (h.line_lead h₂ g e) e.top_ne k hk
  change (A k).coeff n ≠ 0 at hm
  refine ⟨le_antisymm (e.bound k) (le_of_not_gt fun hlt =>
    hm (natDegree_le_iff_coeff_eq_zero.mp le_rfl _ hlt)),fun he => hm ?_⟩
  rw [he,coeff_zero]

end SilentFour

end
end OctonionRank.RankTwenty
