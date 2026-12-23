module

public import OctonionRank.RankTwenty.SilentFour

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


theorem projDim_le_dim (a : Factors F) (W : Space F) (I : LabelSet) :
    projDim a W I ≤ finrank F W := by have := projDim_add a W I; omega

theorem projDim_le_card (a : Factors F) (W : Space F) (I : LabelSet) :
    projDim a W I ≤ I.card := (projDim_rank _ _ _).trans (localRank_le _ _)

theorem projDim_union_le (b : Factors F) (W : Space F) (G I : LabelSet) :
    projDim b W (G ∪ I) ≤ projDim b W G + projDim b W I := by
  rw [projDim_union,add_comm]
  exact Nat.add_le_add_right (projDim_mono b inf_le_left G) _

theorem projDim_trim (h : used a W ∩ I ⊆ G) :
    projDim a W I ≤ projDim a W G := by
  have hle : W ⊓ (evaluate a G).ker ≤ W ⊓ (evaluate a I).ker := by
    intro u hu
    refine ⟨hu.1,mem_evaluate_ker.mpr fun i hi => ?_⟩
    by_contra hn
    exact hn (mem_evaluate_ker.mp hu.2 i
      (h (Finset.mem_inter.mpr ⟨mem_used.mpr ⟨u,hu.1,hn⟩,hi⟩)))
  have := projDim_add a W I
  have := projDim_add a W G
  have := Submodule.finrank_mono hle
  omega

theorem projDim_of_ker (h : (evaluate a I).ker = ⊥) (W : Space F) :
    projDim a W I = finrank F W := by
  have hh := projDim_add a W I
  rwa [h,inf_bot_eq,finrank_bot,add_zero] at hh

theorem used_shortened (b : Factors F) (P : Space F) (s G : LabelSet) :
    used b (shortened b P s G) ∩ s ⊆ G := by
  intro i hi
  obtain ⟨hu,hi⟩ := Finset.mem_inter.mp hi
  obtain ⟨v,hv,hb⟩ := mem_used.mp hu
  exact short_local hv (Finset.mem_inter.mpr ⟨mem_supp.mpr hb,hi⟩)

theorem short_of_used (hW : W ≤ P) (h : used a W ∩ s ⊆ G) :
    W ≤ shortened a P s G := by
  intro u hu
  apply mem_short.mpr
  refine ⟨hW hu,?_⟩
  intro i hi' hn'
  by_contra hn
  exact hn' (h (Finset.mem_inter.mpr ⟨mem_used.mpr ⟨u,hu,hn⟩,hi'⟩))

theorem projDim_bound {n : ℕ} (ha : used a W = I) (hs : G ⊆ I)
    (hn : n ≤ (used a (W ⊓ (evaluate a G).ker)).card) :
    G.card + n ≤ I.card := by
  have hh := used_inf_ker a G W
  rw [ha] at hh
  have := hn.trans (Finset.card_le_card hh)
  have := Finset.card_sdiff_add_card_eq_card hs
  omega

theorem Law.four_group_bound [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (hp : Singular P) (hd : finrank F P = 4) (hi : used a P = I) (hg : G ⊆ I)
    (hr : projDim a P G ≤ 1) : G.card + 11 ≤ I.card := by
  apply projDim_bound hi hg
  exact (h.cap3 h2).mono (hp.restrict inf_le_left) (by have := projDim_add a P G; omega)

theorem Law.four_line_bound [Infinite F] (h : Law a b c)
    (hd : finrank F P = 4) (hi : used a P = I) (hg : G ⊆ I)
    (hr : projDim a P G ≤ 2) : G.card + 8 ≤ I.card := by
  apply projDim_bound hi hg
  exact h.weight_two (by have := projDim_add a P G; omega)

namespace SilentFour
variable (r : SilentFour a b c x I)
include r

/-- The pairing of the two kernels bounds the dimension of any
shortening in the second kernel by the first evaluation rank. -/
theorem Q_rank (hu : W ≤ nextKernel x) (hs : used c W ∩ I ⊆ G) :
    finrank F W ≤ projDim a (prevKernel x) G := by
  obtain ⟨g,hg⟩ := exists_polar_eq_one r.base.1
  let A := (prevKernel x).map (evaluate a G)
  let f : W →ₗ[F] Dual F A := (LinearMap.comp (weighted (weights b g G))
    ((evaluate c G).domRestrict W)).compl₂ A.subtype
  have hin : Function.Injective f := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    have hnv : (v : Vec 8 F) ≠ 0 := fun he => hn (Subtype.ext he)
    obtain ⟨u,hup,he⟩ := pair_nonzero_right r.base (hu v.property) hnv hg
    apply he
    rw [cyc_rot,r.law.rot.trim g v u G]
    · exact DFunLike.congr_fun hv
        (⟨evaluate a G u,Submodule.mem_map_of_mem hup⟩ : A)
    · intro i hi
      right
      by_cases hz : c i v = 0
      · exact Or.inl hz
      exact Or.inr (notMem_supp.mp fun hi' => hi (hs (Finset.mem_inter.mpr
        ⟨mem_used.mpr ⟨v,v.property,hz⟩,r.H_labels hup hi'⟩)))
  have hh := finrank_le_finrank_of_injective hin
  rwa [Subspace.dual_finrank_eq] at hh

theorem short_Q (G : LabelSet) :
    finrank F (shortened c (nextKernel x) I G) ≤ projDim a (prevKernel x) G :=
  r.Q_rank (short_le _ _ _ _) (used_shortened _ _ _ _)

end SilentFour

end
end OctonionRank.RankTwenty
