module

public import OctonionRank.RankTwenty.SixGroupSize

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


theorem LabelBasis.separate {l : Fin 3 → Labels} {r : Fin 3 → Vec 8 F}
    (e : LabelBasis a W l r) {m n : Fin 3} (hmn : m ≠ n) :
    Disjoint (group a W (l m)) (group a W (l n)) := by
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  have hm := group_kill (e.mem m) (e.off hmn.symm) hk'
  exact e.on m ((mem_group.mp hk).2.le (show r m ∈ W ⊓ (a k).ker from ⟨e.mem m,hm⟩)).2

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


/-- A rank-two shortening in B already sees all seven missing
coordinates if the opposite point has weight six. -/
theorem B_saturate (hw : w ∈ W) (hn : w ≠ 0) (hk : w ∈ (evaluate a G).ker)
    (he : (supp a w).card = 6) (hu : 3 ≤ finrank F (shortened b (prevKernel z) s G)) :
    s \ supp a w ⊆ G := by
  let J := (supp a w)ᶜ
  have hJ : J.card = 13 := by have := card19 (supp a w); unfold J; omega
  have hs : Six c a b w J := ⟨h.six.law.rot.rot,h.six.two,h.six.floor.rot.rot,
    ⟨hn,h.flag.sing _ hw⟩,(compl_compl _).symm,hJ⟩
  have hl : shortened b (prevKernel z) s G ≤ cutBy b J := by
    rw [cutBy,show Jᶜ = supp a w from compl_compl _]
    apply le_trans inf_le_right
    apply ker_mono
    intro k h'
    exact Finset.mem_sdiff.mpr ⟨h.active.le (supp_subset hw h'),
      fun hm => mem_supp.mp h' (mem_evaluate_ker.mp hk _ hm)⟩
  have hh := Submodule.eq_of_le_of_finrank_le hl (hs.dimZ.le.trans hu)
  intro k h'
  obtain ⟨hks,hkn⟩ := Finset.mem_sdiff.mp h'
  have hm : k ∈ used b (cutBy b J) := hs.full_both.2.ge (Finset.mem_compl.mpr hkn)
  obtain ⟨u,hm,hn⟩ := mem_used.mp hm
  exact short_local (hh.ge hm) (Finset.mem_inter.mpr ⟨mem_supp.mpr hn,hks⟩)

omit [Infinite F] in
theorem B_union (g : SupportedB a b W z s i) (f : SupportedB a b W z s j)
    (hd : Disjoint (group a W i) (group a W j)) :
    3 ≤ finrank F (shortened b (prevKernel z) s (group a W i ∪ group a W j)) := by
  have hlt : liftB a b W z s i < shortened b (prevKernel z) s (group a W i ∪ group a W j) := by
    refine lt_of_le_not_ge (short_mono _ _ _ Finset.subset_union_left) ?_
    intro hh
    obtain ⟨u,hu,hn⟩ := h.B_choose f
    obtain ⟨k,hk⟩ := h.B_local_nonempty hn
    exact Finset.disjoint_left.mp hd (short_local (hh
      (short_mono _ _ _ Finset.subset_union_right hu)) hk) (short_local hu hk)
  have := Submodule.finrank_lt_finrank_of_lt hlt
  rw [g.pencil.dim] at this
  omega

theorem B_secant_of_three (h₁ : 3 ≤ (group a W i).card) (h₂ : 3 ≤ (group a W j).card)
    (g : SupportedB a b W z s i)
    (f : SupportedB a b W z s j) (hd : Disjoint (group a W i) (group a W j))
    (hw : w ∈ W) (hn : w ≠ 0) (hi : a i w = 0) (hj : a j w = 0) :
    s \ supp a w ⊆ group a W i ∪ group a W j := by
  let G := group a W i ∪ group a W j
  have hk : w ∈ (evaluate a G).ker := by
    apply mem_evaluate_ker.mpr
    intro n hm
    rcases Finset.mem_union.mp hm with hg|hf
    · exact group_kill hw hi hg
    exact group_kill hw hj hf
  have hs : G ⊆ s \ supp a w := fun _ hm => Finset.mem_sdiff.mpr
    ⟨h.active.le (Finset.union_subset (group_sub _ _ _) (group_sub _ _ _) hm),
      notMem_supp.mpr (mem_evaluate_ker.mp hk _ hm)⟩
  by_cases he : (supp a w).card = 6
  · exact h.B_saturate hw hn hk he (h.B_union g f hd)
  apply (Finset.eq_of_subset_of_card_le hs _).ge
  have := h.pair.lowA _ ⟨hn,h.flag.sing _ hw⟩
  have := Finset.card_sdiff_add_card_eq_card ((supp_subset (a := a) hw).trans h.active.le)
  have := h.thirteen
  unfold G
  rw [Finset.card_union_of_disjoint hd]
  omega

theorem B_secant (hz : z ∉ Z) (g : SupportedB a b W z s i)
    (f : SupportedB a b W z s j) (hd : Disjoint (group a W i) (group a W j))
    (hw : w ∈ W) (hn : w ≠ 0) (hi : a i w = 0) (hj : a j w = 0) :
    s \ supp a w ⊆ group a W i ∪ group a W j := by
  exact h.B_secant_of_three (h.B_group_three hz g) (h.B_group_three hz f) g f hd hw hn hi hj

theorem B_outside {l : Fin 3 → Labels} {r : Fin 3 → Vec 8 F}
    (hz : z ∉ Z) (e : BThree a b W z s l r) (hi : i ∈ s)
    (ho : ∀ n, i ∉ group a W (l n)) (k : Fin 3) : a i (r k) ≠ 0 := by
  obtain ⟨m,n,hkm,hkn,hmn⟩ := three_away k
  intro he
  have hh := h.B_secant hz (e.supported m) (e.supported n) (e.basis.separate hmn)
    (e.basis.mem k) (e.basis.ne k) (e.basis.off hkm.symm) (e.basis.off hkn.symm)
    (Finset.mem_sdiff.mpr ⟨hi,notMem_supp.mpr he⟩)
  exact (Finset.mem_union.mp hh).elim (ho _) (ho _)


end SixCut

end
end OctonionRank.RankTwenty
