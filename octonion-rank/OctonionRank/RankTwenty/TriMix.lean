module

public import OctonionRank.RankTwenty.TriPlane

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


theorem pivot_split (e : BThree a b W z s l r₀) :
    (∃ d ∈ multiplierSpace a c W Z s, projDim a W (lanes s d) = 1) ∧
    (∃ d ∈ multiplierSpace a c W Z s, projDim a W (lanes s d) = 2) := by
  obtain ⟨p⟩ : Nonempty (PivotsOn a c W Z s 2) := by
    have ht := h.C_two
    rw [← h.active] at ht ⊢
    exact pick_on ht
  have hr (j : Fin 2) : projDim a W (lanes s (p.d j)) = 1 ∨
      projDim a W (lanes s (p.d j)) = 2 := by
    have hh := p.first_dim j
    change projDim a W _ + 2 ≤ projDim c Z s + 1 at hh
    rw [h.Zdim] at hh
    have := projDim_pos_of_active ((lanes_sub _ _).trans h.active.ge)
      (lanes_nonempty (p.d_ne j))
    omega
  rcases hr 0 with he|he <;> rcases hr 1 with hf|hf
  · exact (h.different_kernels p ((h.short_cut (p.mem 0) he e).trans
      (h.short_cut (p.mem 1) hf e).symm)).elim
  · exact ⟨⟨_,p.mem 0,he⟩,⟨_,p.mem 1,hf⟩⟩
  · exact ⟨⟨_,p.mem 1,hf⟩,⟨_,p.mem 0,he⟩⟩
  obtain ⟨i,hi,he'⟩ := h.plane_index (p.mem 0) he e
  obtain ⟨j,hj,hf'⟩ := h.plane_index (p.mem 1) hf e
  have hij : i = j := by
    by_contra hne
    exact e.apart hne ((same_group_iff (e.basis.active i) (e.basis.active j)).mpr
      (hi.symm.trans hj))
  subst j
  exact (h.different_kernels p (he'.trans hf'.symm)).elim

theorem singleton_at (e : BThree a b W z s l r₀)
    {k : Fin 3} (he : omittedSpace a x (I \ s) = W ⊓ (a (l k)).ker) :
    ∃ v ∈ Z, v ∈ liftC a c W x s (l k) ∧ v ≠ 0 := by
  obtain ⟨d,hd,hr⟩ := (h.pivot_split e).1
  obtain ⟨i,hi⟩ : (lanes s d).Nonempty := by
    have := projDim_le_card a W (lanes s d)
    exact Finset.card_pos.mp (by omega)
  obtain ⟨v,hv,hl,hn⟩ := h.short_point hd hr hi
  have hi' := h.active.ge (lanes_sub _ _ hi)
  have hh := h.single_plane e h.missing.le hi' hl (cutBy_mem.mp (h.Zsub hv)) (h.off_center hv hn)
  have hg := (same_group_iff hi' (e.basis.active k)).mpr (hh.symm.trans he)
  unfold liftC at hl ⊢
  rw [hg] at hl
  exact ⟨v,hv,hl,hn⟩

theorem plane_kill (hd : d₀ ∈ multiplierSpace a c W Z s) (hr : projDim a W (lanes s d₀) = 2)
    (hi : i ∈ used a W) :
    ∃ v ∈ shortened c Z s (lanes s d₀), v ≠ 0 ∧ v ∈ (evaluate c (group a W i)).ker := by
  have hh := h.short_exact hd
  have hm := matched_group_one h.active hd hr (hh.le.trans hr.le) hi
  have := projDim_add c (shortened c Z s (lanes s d₀)) (group a W i)
  obtain ⟨v,hv,hn⟩ := exists_nonzero_of_dim (W := shortened c Z s (lanes s d₀) ⊓
    (evaluate c (group a W i)).ker) (by omega)
  exact ⟨_,hv.1,hn,hv.2⟩

end TriCut

end
end OctonionRank.RankTwenty
