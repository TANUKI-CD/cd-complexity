module

public import OctonionRank.RankTwenty.EdgeTest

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

open Board Hilbert.System Initial
variable {a b c : Factors F}

open TwoStep
variable {R H : X → Submodule F (Maps F)} {S : Set (Site X (Maps F))}

namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

variable [DecidableEq ι] [Finite ι]


variable [Finite σ] [IsAlgClosed F] {P Q : System (ambient B) E}

theorem controlled (hb : B.Complete) (h₂ : (2:F) ≠ 0) (hg : Generates x z u v)
    (hl : Law a b c) (hm : Floor a b c 10)
    (hS : S ⊆ allPairs A) (hp : Presented P Q (support W A a b c S)) :
    Edge.Controlled (edges (x+z) P - edges (x+z) Q) x z u v w := by
  have he := (records hp.top hb (x+z)).sub (records hp.bot hb (x+z))
  refine ⟨h.weight,(lower hp.top hb _).sub (lower hp.bot hb _),?_,fun i => (he.left i).1,
    ?_,h.pair_on hb h₂ hl hm hS hp,?_⟩
  · obtain ⟨i,hi⟩ := corner hp.top hb (x+z)
    obtain ⟨j,hj⟩ := corner hp.bot hb (x+z)
    exact ⟨_,_,(hi.mono (le_max_left i j)).sub (hj.mono (le_max_right i j)),
      h.order_on hb h₂ hg hl hm hS hp⟩
  · intro i
    have hi := present_first hp i
    have hc := Cone.entire_complete (E := Maps F) hb (mapBasis F)
    rw [delta_first]
    exact Whole.subst (delta_integral hi.top hi.bot hc) _
  intro i
  exact (h.right_relations hb hp.top _ i).sub (h.right_relations hb hp.bot _ i)

omit [IsAlgClosed F] in
theorem present (hb : B.Complete) (hs : S ⊆ allPairs A) (hc : (ambient B).Closed S)
    (hz : ∀ t ∈ S, detSum A a b c t = 0) :
    let C := rowChain B A a b c (x+z)
    let M := support W A a b c S
    Presented (C.cycles S) (C.boundaries S (period (x+z))) M ∧
    Presented (C.flip.cycles S) (C.flip.boundaries S 0) M := by
  have hN := h.row_nice a b c (x+z)
  have hC := h.row_closed hb hs hz
  obtain ⟨hP,hQ⟩ := h.row_support hb hs hc hz
  exact ⟨Presented.cycles hN hC hP,Presented.cycles hN.flip hC.flip hQ⟩

theorem ready (hb : B.Complete) (h₂ : (2:F) ≠ 0) (hg : Generates x z u v)
    (hl : Law a b c) (hm : Floor a b c 10) :
    Edge.Ready (edgePair (x+z) (rowChain B A a b c (x+z)) (leftSide W A)) x z u v w := by
  have hs := left_sub W A
  obtain ⟨he,ho⟩ := h.present hb hs (h.left_closed hb h₂) (h.left_zero hl)
  exact ⟨h.controlled hb h₂ hg hl hm hs he,h.controlled hb h₂ hg hl hm hs ho⟩

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
