module

public import OctonionRank.RankTwenty.InnerProduct

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

variable {l : Fin 3 → Labels} {r₀ : Fin 3 → Vec 8 F}


theorem NullFlag.C_short_rank (f : NullFlag W x z) (h : Law a b c) (hs : used a W = s)
    (hz : Z ≤ nextKernel x) (hn : ∀ v ∈ Z, v ≠ 0 → v ∉ Submodule.span F {z})
    (G : LabelSet) : finrank F (shortened c Z s G) ≤ projDim a W G := by
  obtain ⟨g,hg⟩ := exists_polar_eq_one f.first.1
  let A := W.map (evaluate a G)
  let U := shortened c Z s G
  let L : U →ₗ[F] Dual F A := (LinearMap.comp (weighted (weights b g G))
    ((evaluate c G).domRestrict U)).compl₂ A.subtype
  have hi : Function.Injective L := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro v hv
    by_contra hn'
    apply hn _ v.property.1 (fun he => hn' (Subtype.ext he))
    apply f.q_center hg (hz v.property.1)
    intro w hw
    rw [cyc_rot,h.rot.trim g v w G]
    · exact DFunLike.congr_fun hv
        (⟨evaluate a G w,Submodule.mem_map_of_mem hw⟩ : A)
    intro i hi
    right
    by_cases hh : i ∈ s
    · exact Or.inl ((mem_short.mp v.property).2 i hh hi)
    exact Or.inr (notMem_supp.mp fun hi' => hh (hs.le (supp_subset hw hi')))
  have hh := finrank_le_finrank_of_injective hi
  rwa [Subspace.dual_finrank_eq] at hh

namespace TriCut
variable (h : TriCut a b c x z I s W Z)
include h


variable [Infinite F] {d₀ : s → F}

theorem short (G : LabelSet) : finrank F (shortened c Z s G) ≤ projDim a W G :=
  h.flag.C_short_rank h.whole.law h.active h.right (fun _ => h.off_center) G

theorem short_exact (hd : d₀ ∈ multiplierSpace a c W Z s) :
    finrank F (shortened c Z s (lanes s d₀)) = projDim a W (lanes s d₀) :=
  le_antisymm (h.short _) ((match_short_rank hd).trans (projDim_le_dim _ _ _))

theorem short_point (hd : d₀ ∈ multiplierSpace a c W Z s)
    (hr : projDim a W (lanes s d₀) = 1) (hi : i ∈ lanes s d₀) :
    ∃ v ∈ Z, v ∈ liftC a c W x s i ∧ v ≠ 0 := by
  obtain ⟨v,hv,hn⟩ := exists_nonzero_of_dim (W := shortened c Z s (lanes s d₀))
    (by rw [h.short_exact hd,hr]; decide)
  have hl := rank_one_in_group ((lanes_sub _ _).trans h.active.ge) hi hr.le
  exact ⟨v,hv.1,⟨h.right hv.1,(short_mono c Z s hl hv).2⟩,hn⟩

theorem short_cut (hd : d₀ ∈ multiplierSpace a c W Z s)
    (hr : projDim a W (lanes s d₀) = 1) (e : BThree a b W z s l r₀) :
    W ⊓ (evaluate a (lanes s d₀)).ker = omittedSpace a x (I \ s) := by
  obtain ⟨i,hi⟩ : (lanes s d₀).Nonempty := by
    have := projDim_le_card a W (lanes s d₀)
    exact Finset.card_pos.mp (by omega)
  obtain ⟨v,hv,hl,hn⟩ := h.short_point hd hr hi
  have hi' := h.active.ge (lanes_sub _ _ hi)
  rw [h.single_plane e h.missing.le hi' hl (cutBy_mem.mp (h.Zsub hv)) (h.off_center hv hn)]
  exact le_antisymm (fun _ hw => ⟨hw.1,mem_evaluate_ker.mp hw.2 i hi⟩)
    (fun _ hw => ⟨hw.1,projDim_one_kill hi hi' hr.le hw.1 hw.2⟩)

theorem different_kernels (p : PivotsOn a c W Z s 2) :
    W ⊓ (evaluate a (lanes s (p.d 0))).ker ≠ W ⊓ (evaluate a (lanes s (p.d 1))).ker := by
  intro he
  let U := lanes s (p.d 0) ∪ lanes s (p.d 1)
  have hh := p.add_lane (p.p_notin (show (0:Fin 2) ≠ 1 by decide))
  rw [h.short_exact (p.mem 1)] at hh
  have hi := hh.trans (h.short U)
  have hk := projDim_add a W U
  have hl := projDim_add a W (lanes s (p.d 1))
  rw [show U = lanes s (p.d 0) ∪ lanes s (p.d 1) from rfl,ker_union,← inf_assoc,
    he,inf_assoc,inf_idem] at hk
  unfold U at hi
  omega

end TriCut

end
end OctonionRank.RankTwenty
