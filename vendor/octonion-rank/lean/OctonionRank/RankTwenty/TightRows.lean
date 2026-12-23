module

public import OctonionRank.RankTwenty.FourDouble

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}

/-- A local evaluation space of dimension at most three whose
shortenings on lines and points have the expected upper bounds. -/
structure TightRows (a b : Factors F) (W P : Space F) (s : LabelSet) : Prop where
  active : used a W = s
  ker : (evaluate b s).ker ≤ P
  dim : projDim b P s ≤ 3
  bound : ∀ G, G ⊆ s → G.Nonempty → projDim a W G ≤ 2 →
    projDim b (shortened b P s G) s ≤ projDim a W G

def OneRow (a b : Factors F) (W P : Space F) (s : LabelSet) (i : Labels) : Prop :=
  i ∈ used a W ∧ ∃ v ∈ shortened b P s (group a W i), b i v ≠ 0

namespace TightRows
variable (f : TightRows a b W P s)
include f


theorem extra_rank (hd : δ ∈ multiplierSpace a b W P s)
    (he : ε ∈ multiplierSpace a b W P s) (hr : projDim a W (lanes s δ) = 2) :
    projDim a W (lanes s ε \ lanes s δ) ≤ 1 := by
  let G := lanes s δ
  let H := lanes s ε
  let L := shortened b P s G
  have hk : L ≤ P ⊓ (evaluate b (H \ G)).ker :=
    le_inf (short_le _ _ _ _) (short_kernel (Finset.sdiff_subset.trans (lanes_sub _ _))
      Finset.sdiff_disjoint)
  have hl : 2 ≤ projDim b L s := hr.ge.trans (match_short_rank hd)
  have hh := short_rank f.ker G
  change projDim b L s + _ = finrank F L at hh
  have hu := dim_map_of_le (evaluate b s) f.ker
  change projDim b P s + _ = _ at hu
  have hb := match_subrank he (show H \ G ⊆ H from Finset.sdiff_subset)
  refine (hb.trans (projDim_mono b (short_le _ _ _ _) _)).trans ?_
  have := projDim_add b P (H \ G)
  have := Submodule.finrank_mono hk
  have := f.dim
  omega

theorem one (p : PivotsOn a b W P s 2) (k : Fin 2)
    (hr : projDim a W (lanes s (p.d k)) ≤ 1) :
    OneRow a b W P s (p.p k) := by
  have hh := rank_one_in_group ((lanes_sub _ _).trans f.active.ge) (p.p_in k) hr
  have ha := f.active.ge (p.p k).property
  obtain ⟨w,hw,ha'⟩ := mem_used.mp ha
  obtain ⟨v,hv,hf⟩ := fit_exists (p.mem k) hw
  exact ⟨ha,v,short_mono _ _ _ hh (hf.short hv),
    by rw [hf (p.p k)]; exact mul_ne_zero (lanes_mem.mp (p.p_in k)) ha'⟩

theorem two (p : PivotsOn a b W P s 2)
    (hr : ∀ k, projDim a W (lanes s (p.d k)) ≤ 1) :
    group a W (p.p 0) ≠ group a W (p.p 1) := by
  intro he
  let G := group a W (p.p 1)
  have hl : 2 ≤ projDim b (shortened b P s G) s := by
    have hh := p.selected_dim G Finset.univ (by
      intro j _
      have h₁ := rank_one_in_group ((lanes_sub _ _).trans f.active.ge) (p.p_in j) (hr j)
      fin_cases j
      · exact h₁.trans he.le
      exact h₁)
    rw [Finset.card_univ,Fintype.card_fin] at hh
    exact hh
  have hi := f.active.ge (p.p 1).property
  have h₁ : projDim a W G = 1 := group_one_rank hi
  have := hl.trans (f.bound G ((group_sub _ _ _).trans f.active.le)
    ⟨_,group_self hi⟩ (by omega))
  omega

end TightRows

end
end OctonionRank.RankTwenty
