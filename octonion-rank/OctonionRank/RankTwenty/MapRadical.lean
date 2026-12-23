module

public import OctonionRank.RankTwenty.MapCenter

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

def NormalList (x z u v w : Γ) (l : List Γ) :=
  ∃ l₁ l₂, Enumerates l₁ (normalD x z u v w) ∧ Enumerates l₂ (skewD x z u v w) ∧ l = l₁++l₂

def InnerList (x z u v w : Γ) (l : List Γ) :=
  ∃ l₁ l₂, Enumerates l₁ (symD x z u v w) ∧ Enumerates l₂ (pointD x z u v w) ∧ l = l₁++l₂

theorem pair_card : Fintype.card (PairLT Three) = 3 ∧ Fintype.card (PairLE Three) = 6 := by
  decide

theorem normal_length {x z u v w : Γ} {l : List Γ} (h : NormalList x z u v w l) : l.length = 15 := by
  obtain ⟨_,_,ha,hb,rfl⟩ := h
  rw [List.length_append,ha.length,hb.length,pair_card.1]
  simp [Three,Right]

theorem inner_length {x z u v w : Γ} {l : List Γ} (h : InnerList x z u v w l) : l.length = 9 := by
  obtain ⟨_,_,ha,hb,rfl⟩ := h
  rw [List.length_append,ha.length,hb.length,pair_card.2]
  simp [Three]

namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

theorem cut [DecidableEq ι] (hb : B.Complete) [Finite ι] (h₂ : (2:F) ≠ 0) :
    ∃ l, NormalList x z u v w l ∧
      ExactCuts B (allMaps (Vec 8 F) A) (radicals W A) l ∧
      ∃ k, InnerList x z u v w k ∧ ExactCuts B (radicals W A) (fun _ => ⊥) k := by
  obtain ⟨l₁,h₁,h₁'⟩ := h.normal_cuts
  obtain ⟨l₂,h₂',h₂''⟩ := h.skew_cuts h₂
  obtain ⟨l₃,h₃,h₃'⟩ := h.sym_cuts h₂
  obtain ⟨l₄,h₄,h₄'⟩ := h.point_cuts
  have ha : NormalList x z u v w (l₁++l₂) := ⟨_,_,h₁,h₂',rfl⟩
  have hc : InnerList x z u v w (l₃++l₄) := ⟨_,_,h₃,h₄,rfl⟩
  have he := (h₁'.append h₂'').exact_append (h₃'.append h₄') (fun t => by
    rw [(h.maps_family hb).dim,finrank_bot,normal_length ha,inner_length hc])
  exact ⟨_,ha,he.1,_,hc,he.2⟩

theorem radical_family [DecidableEq ι] [Finite ι] (hb : B.Complete) (h₂ : (2:F) ≠ 0) :
    Family (E := Maps F) B (radicals W A) 9 := by
  obtain ⟨l,hl,hc,_⟩ := h.cut hb h₂
  have he := hc.family (h.maps_family hb)
  rw [normal_length hl] at he
  exact he

theorem cut_all [DecidableEq ι] [Finite ι] (hb : B.Complete) :
    ∃ l, Enumerates l (universalD x z u v w) ∧
      ExactCuts B (allMaps (Vec 8 F) A) (fun _ => ⊥) l := by
  obtain ⟨l,hl,hc⟩ := h.full_cuts
  exact ⟨l,hl,hc,fun t => by rw [(h.maps_family hb).dim,finrank_bot,hl.length]; simp [Three]⟩

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
