module

public import OctonionRank.RankTwenty.VectorLineRank

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X Y ι ρ : Type*} {B : Cone F (Degrees ι) X σ}
  {p q r : X → Vec 8 F} {W U V : X → Space F}
  {x y z u v w d : Degrees ι} {o : X}

variable {A : X → Three → Vec 8 F} {L M : X → Map8 F} {e : Degrees ι}
open CyclicTest

def mixedDegree (u v w y : Γ) :=
  Sum.elim (pairDegree (triple u v w)) (fun j => triple u v w j + y)

theorem mixed_sum (u v w y : Γ) :
    (∑ k, t (mixedDegree u v w y k)) =
      (t u * t v + t u * t w + t v * t w) + t y * (t u + t v + t w) := by
  rw [mixedDegree,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,pairDegree,t_add]
  rw [pair_sum (fun i => t (triple u v w i))]
  simp [triple,Fin.sum_univ_succ]
  ring

theorem three_sum (u v w : Γ) : (∑ k, t (triple u v w k)) = t u + t v + t w := by
  simp [triple,Fin.sum_univ_succ,add_assoc]

theorem regular_cross {s : ℕ} (hf : Family B W s)
    (hl : RegularMap B W d L) (hm : RegularMap B W e M) :
    RegularMap B (outerSpace ∘ W) (d+e) (fun t => crosses (L t) (M t)) := by
  apply regular_contract hf
  intro x a b ha hb
  have h := regular_partner (hl ha) (hm hb)
  simp only [zero_add] at h
  simp only [crosses_outer]
  exact h

namespace Joint
variable (h : Joint B W A p q r L M x z y u v w d e)
include h

theorem mixed_lines :
    HasLines B (fun t => mixedSpace (W t) (A t) (r t)) (mixedDegree u v w y) := by
  have hg : RegularMap B W y (fun t => outer F (r t)) := by
    intro x g u hu
    rw [add_comm]
    exact (h.third x).bilinear hu.1 (outer F)
  have ha := h.geometry.lines.image hg (fun t => (outer_inj (h.point t).ne).injOn)
    (fun _ => rfl)
  have ht : HasLines B (fun t => skewPart F (A t)) (pairDegree (triple u v w)) :=
    ⟨_,_,h.filtered.wedge,rfl⟩
  exact ht.sup ha (fun t => mixed_disjoint (h.point t).ne _ _)

theorem mixed_dim (t : X) : finrank F (mixedSpace (W t) (A t) (r t)) = 6 := by
  have hh := h.mixed_lines.dim t
  rw [Fintype.card_sum] at hh
  have he := ordered_card Three
  rw [Fintype.card_fin] at he hh
  omega

end Joint

end Triality

end
end OctonionRank.RankTwenty.Hilbert
