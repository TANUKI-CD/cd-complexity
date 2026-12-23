module

public import OctonionRank.RankTwenty.MapRowFlag

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X ρ τ : Type*} {B : Cone F Γ X σ}
    {U W P : X → Submodule F E} {d : Γ} {l k : List Γ} {n : ℕ}
    {p : X → Module.Dual F E}

inductive Cuts (B : Cone F Γ X σ) :
    (X → Submodule F E) → (X → Submodule F E) → List Γ → Prop
  | nil (U : X → Submodule F E) : Cuts B U U []
  | cons {U W : X → Submodule F E} {d : Γ} {p : X → Module.Dual F E} {l : List Γ} (hp : RegularMap B U d p)
      (tail : Cuts B (nulls U p) W l) : Cuts B U W (d :: l)

structure ExactCuts (B : Cone F Γ X σ) (U W : X → Submodule F E) (l : List Γ) : Prop where
  cuts : Cuts B U W l
  dim : ∀ t, finrank F (U t) = finrank F (W t) + l.length

namespace Cuts

theorem append (h : Cuts B U W l) (g : Cuts B W P k) : Cuts B U P (l++k) := by
  induction h with
  | nil => exact g
  | cons hp _ ih => exact .cons hp (ih g)

theorem single (hp : RegularMap B U d p) : Cuts B U (nulls U p) [d] :=
  .cons hp (.nil _)

theorem le (h : Cuts B U W l) (t : X) : W t ≤ U t := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans inf_le_left

variable [FiniteDimensional F E]

theorem bound (h : Cuts B U W l) (t : X) :
    finrank F (U t) ≤ finrank F (W t) + l.length := by
  induction h with
  | nil => exact le_rfl
  | @cons U W d p l _ _ ih =>
    have hu : finrank F ((U t).map (p t)) ≤ 1 := by
      simpa using (Submodule.finrank_le ((U t).map (p t)))
    have hh := sub_rank (p t) (U t)
    change finrank F ↥(U t ⊓ (p t).ker) ≤ _ at ih
    rw [List.length_cons]
    omega

theorem exact_append (h : Cuts B U W l) (g : Cuts B W P k)
    (hd : ∀ t, finrank F (U t) = finrank F (P t) + l.length + k.length) :
    ExactCuts B U W l ∧ ExactCuts B W P k := by
  have hh (t : X) := h.bound t
  have hg (t : X) := g.bound t
  constructor
  · exact ⟨h,fun t => by have := hh t; have := hg t; have := hd t; omega⟩
  exact ⟨g,fun t => by have := hh t; have := hg t; have := hd t; omega⟩

end Cuts

namespace ExactCuts
variable [FiniteDimensional F E]

theorem head (h : ExactCuts B U W (d::l)) :
    ∃ p : X → Module.Dual F E, RegularMap B U d p ∧
      (∀ t, images U p t = ⊤) ∧ ExactCuts B (nulls U p) W l := by
  obtain ⟨hc,hd⟩ := h
  cases hc with
  | @cons _ _ _ p _ hp ht =>
    have he := (Cuts.single hp).exact_append ht (by
      intro t
      rw [hd,List.length_singleton,List.length_cons]; omega)
    refine ⟨p,hp,fun t => ?_,he.2⟩
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,finrank_self]
    have hh := sub_rank (p t) (U t)
    rw [he.1.dim,List.length_singleton] at hh
    unfold images
    unfold nulls at hh
    omega

end ExactCuts

end
end OctonionRank.RankTwenty.Hilbert
