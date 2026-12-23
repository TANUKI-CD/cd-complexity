module

public import OctonionRank.RankTwenty.RowRelations

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Edge
variable {A B C D : Edge Γ} {F : Index (Γ × ℤ × ℤ)} {k : ℕ} {g : Γ} {n b c m : ℤ}

open Triality CyclicTest
variable {x z u v w : Γ} {l r : ℤ}


structure Controlled (A : Edge Γ) (x z u v w : Γ) : Prop where
  det : u+v+w = x+z
  low : A.Lower
  high : ∃ F m, A.Corner F m ∧ Order F 5
  poly : ∀ c, Poly (A.1 c)
  whole : ∀ c, Whole (A.1 c)
  pair : ∀ c, Satisfies (A.1 c) (pairSet x z u v w)
  base : ∀ b, Satisfies (A.2 b) (send (incl Γ) '' Triality.relations x z u v w)

def small (A : Edge Γ) (l : ℤ) := ∀ i < l, A.1 i = 0 ∧ A.2 i = 0
def large (A : Edge Γ) (m : ℤ) := ∃ F, A.Corner F m ∧ Order F 5

theorem small.mono (h : A.small l) (hh : r ≤ l) : A.small r :=
  fun i hi => h i (hi.trans_le hh)

theorem large.mono (h : A.large m) (hh : m ≤ r) : A.large r := by
  obtain ⟨_,hc,ho⟩ := h
  exact ⟨_,hc.mono hh,ho⟩

namespace Controlled
variable (h : A.Controlled x z u v w)
include h

theorem finite : A.FiniteSum := by
  obtain ⟨_,_,hc,_⟩ := h.high
  exact hc.finite h.low

theorem left (c : ℤ) : Satisfies (A.1 c) (send (incl Γ) '' Triality.relations x z u v w) := by
  rw [send_relations]
  apply (h.pair c).mono
  exact Set.Subset.trans (Set.subset_insert _ _)
    (Set.Subset.trans (Set.subset_insert _ _) (Set.subset_insert _ _))

theorem on_residue : Satisfies A.residue (send (incl Γ) '' Triality.relations x z u v w) := by
  obtain ⟨_,_,hc,_⟩ := h.high
  exact satisfies_residue h.low hc h.left h.base

theorem on_negative (l m : ℤ) :
    Satisfies (subst (reverse Γ) (cut A.2 l m)) (send (incl Γ) '' Triality.relations x z u v w) := by
  apply Satisfies.subst
  rw [send_relations,send_relations]
  have he := satisfies_cut h.base l m
  rw [send_relations] at he
  exact he

end Controlled

end Edge

end
end OctonionRank.RankTwenty.Hilbert
