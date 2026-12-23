module

public import OctonionRank.RankTwenty.SixMixed

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {L : Fin 3 → Labels} {r : Fin 3 → Vec 8 F} {m n o : Fin 3}


variable {g : Vec 8 F}

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (f : NullFlag Z y x)
include f


theorem center_overlap : ¬ Disjoint (supp a y) (supp c z) := by
  obtain ⟨_,_,_,_,_,e⟩ := h.single_basis f
  obtain ⟨_,_,_,_,_,d⟩ := (h.back f).single_basis h.flag.dual_flag
  have hs : Disjoint (used b (coreB y z)) (supp a y ∪ supp c z) := by
    apply Finset.disjoint_left.mpr
    intro k hk hm
    obtain ⟨u,hu,hb⟩ := mem_used.mp hk
    rcases Finset.mem_union.mp hm with ha|hc
    · have hh := h.active.le (supp_subset (h.y_mem f) ha)
      rcases Finset.mem_union.mp (h.inside_cover f e hu
        (Finset.mem_inter.mpr ⟨mem_supp.mpr hb,hh⟩)) with hi|hj
      · exact mem_supp.mp ha (group_kill (h.y_mem f) e.left hi)
      exact mem_supp.mp ha (group_kill (h.y_mem f) e.right hj)
    exact Finset.disjoint_left.mp (h.back_silence f d hu) (mem_supp.mpr hb) hc
  intro he
  have hh := disjoint_card (Finset.subset_univ _) (Finset.subset_univ _) hs
  rw [Finset.card_union_of_disjoint he,Finset.card_univ,Fintype.card_fin] at hh
  have := h.six.law.rot.cap3 h.six.two (coreB y z)
    ((prev_singular h.flag.last.1).restrict inf_le_left) (h.common_dim f)
  have := h.pair.lowA _ f.first
  have := h.pair.lowC _ h.flag.last
  omega

theorem center_only (hw : w ∈ W) (he : ∀ i ∈ s, a i w * c i z = 0) : w = 0 := by
  obtain ⟨k,d,hk⟩ := h.back_outside f
  have hm : w ∈ Submodule.span F {y} := by
    apply h.other_center f d hk
    refine ⟨hw,mem_evaluate_ker.mpr fun i hi => ?_⟩
    exact (mul_eq_zero.mp (he i (h.Z_full.le (group_sub _ _ _ hi)))).resolve_right
      (mem_supp.mp (group_subset_supp h.singular_pairing (mem_supp.mpr hk) hi))
  obtain ⟨i,ha,hc⟩ := intersect_supp (h.center_overlap f)
  exact span_form_zero ha hm ((mul_eq_zero.mp (he i (h.active.le
    (supp_subset (h.y_mem f) (mem_supp.mpr ha))))).resolve_right hc)

variable (e : OneOutside a b W z y s L r m n o)
include e

theorem center_basis : r o ∈ Submodule.span F {y} := by
  have hy : y = a (L o) y • r o := by
    apply (e.three.basis.expand (h.y_mem f)).trans
    apply Finset.sum_eq_single_of_mem o (Finset.mem_univ _)
    intro k _ hko
    have hh : k = m ∨ k = n := by
      have := e.mn
      have := e.mo
      have := e.no
      omega
    rcases hh with rfl|rfl
    · rw [e.left,zero_smul]
    rw [e.right,zero_smul]
  exact span_nonzero_mem hy f.first.1 (Submodule.mem_span_singleton_self _)

theorem center_dim (hg : zornPolar x g = 1) :
    7 ≤ finrank F (pairingDiag Z r g).ker := by
  have hl : (pairingDiag Z r g).range < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hm : (fun _ => (1 : F)) ∈ (pairingDiag Z r g).range := by rw [he]; trivial
    obtain ⟨d,hd⟩ := hm
    have hz : r o ∈ nextKernel (d o : Vec 8 F) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr
        (mem_next.mpr (mem_prev.mp (f.left (d o).property))) (h.center_basis f e)
    have hh := (h.flag.q_zero hg (h.right (d o).property) (e.three.basis.mem o)).mpr hz
    exact one_ne_zero ((congrFun hd o).symm.trans hh)
  have hr := Submodule.finrank_lt_finrank_of_lt hl
  have hh := (pairingDiag Z r g).finrank_range_add_finrank_ker
  rw [finrank_pi_fintype] at hh
  simp only [h.pair.dimZ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
  rw [finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
  omega


end SixCut

end
end OctonionRank.RankTwenty
