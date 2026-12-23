module

public import OctonionRank.RankTwenty.TriCut

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {l : Fin 3 → Labels} {r₀ : Fin 3 → Vec 8 F}

theorem BThree.cover (e : BThree a b W z s l r₀) (h : Law a b c)
    (f : NullFlag W x z) (hs : used a W = s)
    (hp : ∀ k, liftB a b W z s (l k) ≤ P) : prevKernel z ≤ P := by
  by_contra hn
  have hlt : prevKernel z ⊓ P < prevKernel z := lt_of_le_of_ne inf_le_left fun he =>
    hn (he.ge.trans inf_le_right)
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  rw [prev_dim f.last] at hd
  obtain ⟨V,hle,hv,hdv⟩ := ((prev_singular f.last.1).restrict
    (show prevKernel z ⊓ P ≤ prevKernel z from inf_le_left)).extend (d := 3) (by omega) (by decide)
  obtain ⟨g⟩ := frame_exists _ hv hdv
  have hw (i : Fin 3) : g.Z ∈ W ⊓ (a (l i)).ker := by
    rw [← (e.supported i).common h hs f.dim]
    exact mem_P_iff.mpr ((le_inf (short_le _ _ _ _) (hp i)).trans (hle.trans g.Z_common))
  exact g.Z_point.1 (e.basis.total _ (hw 0).1 fun i => (hw i).2)

theorem BThree.apart (e : BThree a b W z s l r₀) {i j : Fin 3} (hne : i ≠ j) :
    group a W (l i) ≠ group a W (l j) := by
  intro he
  have hi := group_self (e.basis.active i)
  rw [he] at hi
  exact e.basis.on i (group_kill (e.basis.mem i) (e.basis.off hne.symm) hi)

namespace TriCut
variable (h : TriCut a b c x z I s W Z)
include h


theorem B_of_C [Infinite F] (ht : 3 ≤ matchDim a c W Z s) :
    ∃ l r, BThree a b W z s l r := by
  obtain ⟨p⟩ : Nonempty (PivotsOn a c W Z s 3) := by
    rw [← h.active] at ht ⊢
    exact pick_on ht
  let l := fun k => (p.p k : Labels)
  let H := fun k => group a W (l k)
  let G := H 0 ∪ H 1 ∪ H 2
  have ha (k) : l k ∈ used a W := h.active.ge (p.p k).property
  have hm : 3 ≤ projDim c (shortened c Z s G) s :=
    p.triple_dim h.active.symm h.Zdim 0 1 2 (by decide) (by decide) (by decide)
  have hh : shortened c Z s G = Z := Submodule.eq_of_le_of_finrank_le
    (short_le _ _ _ _) (h.dimZ.le.trans (hm.trans (projDim_le_dim _ _ _)))
  have hg := used_shortened c Z s G
  rw [hh] at hg
  have h₉ := h.Zlive.trans (Finset.card_le_card hg)
  have hl (k : Fin 3) : (H k).card ≤ 3 := by
    have hs := h.whole.law.group_capacity h.flag.dim (ha k)
    rw [h.active,h.size] at hs
    unfold H
    omega
  have hG : G ⊆ s := by
    apply Finset.union_subset (Finset.union_subset _ _) _ <;>
      exact (group_sub a W _).trans h.active.le
  obtain ⟨r,hr⟩ := label_basis a W l h.flag.dim (by
    intro w hw hek
    by_contra hn
    have hk : w ∈ (evaluate a G).ker := by
      apply mem_evaluate_ker.mpr
      intro j hj
      simp only [G,Finset.mem_union] at hj
      rcases hj with (hj|hj)|hj <;> exact group_kill hw (hek _) hj
    have := local_kill_bound h.whole.law hn ((supp_subset hw).trans h.active.le) hk hG h.size
    omega)
  refine ⟨l,r,hr,fun i => h.group_at_eight (ha i) ?_⟩
  have hu := Finset.card_union_le (H 0 ∪ H 1) (H 2)
  have hu' := Finset.card_union_le (H 0) (H 1)
  have := hl 0
  have := hl 1
  have := hl 2
  unfold G at h₉
  rw [h.size]
  change (H i).card + 8 = _
  fin_cases i <;> simp only [Fin.reduceFinMk] <;> omega

theorem basis [Infinite F] : ∃ l r, BThree a b W z s l r := by
  by_cases ht : 3 ≤ matchDim a b W (prevKernel z) s
  · exact h.B_basis ht
  exact h.B_of_C (by have := h.total; omega)

end TriCut

end
end OctonionRank.RankTwenty
