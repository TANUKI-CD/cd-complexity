module

public import OctonionRank.RankTwenty.OrthRows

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


theorem pencil_H (hw : Pencil W) (hs : used c W = s) :
    5 ≤ projDim b (tangent x) s := by
  have hh := Submodule.finrank_mono (show tangent x ⊓ (evaluate b s).ker ≤ commonP W
    from inf_le_right.trans (h.law.ker_usedC hs.le))
  rw [hw.prev.dim] at hh
  have := projDim_add b (tangent x) s
  have := tangent_dim h.base.1
  omega

variable [IsAlgClosed F]

theorem growth (hw : Pencil W) (hl : W ≤ nextKernel x) (hs : used c W = s)
    (hc : s.card ≤ 11) (hb : ∀ G ∈ groups c W, G.card ≤ 3) :
    projDim a (prevKernel x) s + 7 ≤ s.card := by
  obtain ⟨z,hz,hz',he⟩ := h.law.rot.rot.generic hw.ne
  rw [hs] at he
  obtain ⟨v,hv,hn⟩ := away_line hw.dim.ge hz'
  obtain ⟨p,hp⟩ := partner_surj_right h.base (hl hz)
  obtain ⟨q,hq⟩ := partner_surj_right h.base (hl hv)
  have hv' := (supp_subset hv).trans hs.le
  let U := (prevKernel x).map (evaluate a s)
  let R := orthRows b (tangent x) (weights c z s)
  let T := diagonalMap (slopes c z v s)
  have h₁ (p u : Vec 8 F) :
      weighted (weights c z s) (T (evaluate a s p)) (evaluate b s u) = cyc p u v :=
    h.law.weigh_diag _ _ hv' (slope_eq he v)
  have hu : U ≤ R := by
    rintro _ ⟨w,hw,rfl⟩
    exact mem_orthRows.mpr fun _ ht => (h.law.weigh _ _ he.le).trans
      (pair_vanish h.base hw (hl hz) ht)
  have ht : ∀ f ∈ U, T f ∈ R := by
    rintro _ ⟨w,hw,rfl⟩
    exact mem_orthRows.mpr fun _ ht => (h₁ _ _).trans (pair_vanish h.base hw (hl hv) ht)
  have hd : evaluate a s p ∈ R := by
    apply mem_orthRows.mpr
    intro u hu
    rw [h.law.weigh _ _ he.le,← hp,tangent_square hu]
  have hne : T (evaluate a s p) ∉ R := by
    obtain ⟨u,hu,hh⟩ := tangent_pair h.base hz' (hl hv) hn hp
    exact fun h' => hh ((h₁ p u).symm.trans (mem_orthRows.mp h' _ hu))
  have he' : T (evaluate a s q) ∈ R := by
    apply mem_orthRows.mpr
    intro u hu
    rw [h₁,← hq,tangent_square hu]
  have hm : T (evaluate a s p) + evaluate a s q ∈ R := by
    apply mem_orthRows.mpr
    intro u hu
    rw [map_add,LinearMap.add_apply,h₁,h.law.weigh _ _ he.le,← hp,← hq,tangent_alternating hu]
  have hdR : finrank F R + projDim b (tangent x) s = s.card :=
    orthRows_dim (fun i => mem_supp.mp (he.ge i.property)) _ _
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hu (fun eq => hne (ht _ (eq.ge hd))))
  have := h.pencil_H hw hs
  change finrank F U + 7 ≤ s.card
  by_contra! hh
  obtain ⟨L,hL,htL,hbL⟩ := growth_small hu ht hd hne he' hm (by omega)
  have hi := hs.ge.trans ((used_mono hl).trans h.C_sub)
  have := stable_bound hs (hi.trans h.A_full.ge) (fun _ h₀ => h.A_simple (hi h₀))
    hb hL htL (slope_group hw hs hz he hv hn)
  omega

end Four

end
end OctonionRank.RankTwenty
