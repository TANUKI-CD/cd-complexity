module

public import OctonionRank.RankTwenty.TriShort

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

variable {l : Fin 3 → Labels} {r₀ : Fin 3 → Vec 8 F}

namespace TriCut
variable (h : TriCut a b c x z I s W Z)
include h

variable [Infinite F] {d₀ : s → F}


theorem plane_nonzero (hi : i ∈ used a W) (hu : u ∈ liftB a b W z s i)
    (hu' : u ∉ Submodule.span F {x}) (hw : w ∈ W ⊓ (evaluate a G).ker)
    (ha : a i w ≠ 0) (hv : v ∈ shortened c Z s G) (hv' : v ≠ 0) :
    partner u v ≠ 0 := by
  intro he
  have hh := (h.flag.planes_iff hu.1 hu' (h.right hv.1) (h.off_center hv.1 hv')).mp he
  rw [h.flag.B_supported_plane h.whole.law h.active hi hu hu'] at hh
  exact ha (hh.ge ⟨hw.1,ker_of_supportC h.whole.law h.active.le hw hv.2⟩).2

theorem outside_plane (hd : d₀ ∈ multiplierSpace a c W Z s)
    (hr : projDim a W (lanes s d₀) = 2) (hi : SupportedB a b W z s i)
    (hw : w ∈ W ⊓ (evaluate a (lanes s d₀)).ker) (ha : a i w ≠ 0) :
    omittedSpace a x (I \ s) = W ⊓ (a i).ker := by
  obtain ⟨u,hu,hn⟩ := away_line hi.pencil.dim.ge h.whole.base.1
  let V := shortened c Z s (lanes s d₀)
  let Y := V.map (partnerL u)
  have hy : finrank F Y = 2 := by
    have hk : V ⊓ (partnerL u).ker = ⊥ := by
      apply bot_unique
      intro v hv
      apply (Submodule.mem_bot F).mpr
      by_contra hv'
      exact h.plane_nonzero hi.active hu hn hw ha hv.1 hv' (mem_ker.mp hv.2)
    have hm := dim_map_inf (partnerL u) V
    rw [hk,finrank_bot,add_zero] at hm
    exact hm.trans ((h.short_exact hd).trans hr)
  have h₁ : Y ≤ omittedSpace a x (I \ s) := by
    rintro _ ⟨v,hv,rfl⟩
    exact h.product_off hu (h.right hv.1) (cutBy_mem.mp (h.Zsub hv.1))
      (short_kernel ((group_sub _ _ _).trans h.active.le) (group_off hw.1 hw.2 ha) hv)
  have h₂ : Y ≤ W ⊓ prevKernel u := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨h.flag.partner_in hu.1 (h.right hv.1),
      partner_mem ((prev_singular h.flag.last.1) _ hu.1) _⟩
  rw [← h.flag.B_supported_plane h.whole.law h.active hi.active hu hn]
  exact (Submodule.eq_of_le_of_finrank_le h₁ ((h.omitted_le h.missing.le).trans hy.ge)).symm.trans
    (Submodule.eq_of_le_of_finrank_le h₂ ((h.flag.B_plane hu.1 hn).dim.le.trans hy.ge))

theorem plane_index (hd : d₀ ∈ multiplierSpace a c W Z s)
    (hr : projDim a W (lanes s d₀) = 2) (e : BThree a b W z s l r₀) :
    ∃ k, omittedSpace a x (I \ s) = W ⊓ (a (l k)).ker ∧
      W ⊓ (evaluate a (lanes s d₀)).ker = Submodule.span F {r₀ k} := by
  let V := W ⊓ (evaluate a (lanes s d₀)).ker
  have hv : finrank F V = 1 := by
    have hh := projDim_add a W (lanes s d₀)
    rw [hr,h.flag.dim] at hh
    unfold V
    omega
  obtain ⟨w,hw,hn⟩ := exists_nonzero_of_dim (W := V) (by omega)
  obtain ⟨k,hk⟩ : ∃ k, a (l k) w ≠ 0 := by
    by_contra! hh
    exact hn (e.basis.total w hw.1 hh)
  have he := h.outside_plane hd hr (e.supported k) hw hk
  refine ⟨k,he,?_⟩
  have hi (i : Fin 3) (hik : i ≠ k) : a (l i) w = 0 := by
    by_contra hh
    exact e.apart hik ((same_group_iff (e.basis.active i) (e.basis.active k)).mpr
      ((h.outside_plane hd hr (e.supported i) hw hh).symm.trans he))
  have h₁ := e.basis.expand hw.1
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (by
    intro j _ hj
    rw [hi j hj,zero_smul])] at h₁
  exact line_eq_of_one (span_nonzero_mem h₁ hn hw) (e.basis.ne k) hv

end TriCut

end
end OctonionRank.RankTwenty
