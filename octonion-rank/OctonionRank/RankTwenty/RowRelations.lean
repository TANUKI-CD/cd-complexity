module

public import OctonionRank.RankTwenty.RowActive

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


def pairSet (x z u v w : Γ) :=
  pairRelations (x,0) (z,0) (u,0) (v,0) (w,0) (0,(1:ℤ)) (nextX (x,0) (0,1))

theorem send_pairSet (x z u v w : Degrees ι) :
    send (Board.plus (x+z)) '' pairSet x z u v w =
      pairRelations (baseDeg ι x) (baseDeg ι z) (baseDeg ι u) (baseDeg ι v) (baseDeg ι w)
        (mapDeg (x+z)) (nextX (baseDeg ι x) (mapDeg (x+z))) := by
  simp only [pairSet,send_pair,nextX,map_add,plus_base,plus_one]

namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

variable [Finite ι] [DecidableEq ι] [Finite σ] [IsAlgClosed F]
    {P Q : System (ambient B) E}

theorem active_pair (hb : B.Complete) (h₂ : (2:F) ≠ 0) (hl : Law a b c)
    (hm : Floor a b c 10) (D : Set (ActivePoint X F)) (hd : D ⊆ leftMatch W A a b)
    (hc : (activeCone B).Closed D) :
    Satisfies ((activeCone B).sectionAtSet D).polyIndex
      (send (Board.plus (x+z)) '' pairSet x z u v w) := by
  rw [send_pairSet]
  let Z := (Subtype.val : D → ActivePoint X F)
  have hA := h.active_flag.along Z
  have hL := hA.decode (E := Vec 8 F) (T := activeMap ∘ Z)
    (fun t => (hd t.2).1) (fun t => (active_regular B (Z t)).along)
  rw [← map_add] at hL
  have hc' := Cone.entire_complete (E := Maps F) hb (mapBasis F)
  exact hA.pair hL (fun t => h.active_injects hl hm (hd t.2))
    (fun t => h.active_image h₂ hl (hd t.2)) (hc.complete hc')

theorem pair_on (hb : B.Complete) (h₂ : (2:F) ≠ 0) (hl : Law a b c) (hm : Floor a b c 10)
    (hs : S ⊆ allPairs A) (hp : Presented P Q (support W A a b c S)) (i : ℤ) :
    Satisfies ((edges (x+z) P - edges (x+z) Q).1 i) (pairSet x z u v w) := by
  refine first_relations hp hb (x+z) ?_ i
  intro D hd hc
  exact h.active_pair hb h₂ hl hm D (hd.trans (match_start hs)) hc

theorem order_on (hb : B.Complete) (h₂ : (2:F) ≠ 0) (hg : Generates x z u v)
    (hl : Law a b c) (hm : Floor a b c 10) (hs : S ⊆ allPairs A)
    (hp : Presented P Q (support W A a b c S)) :
    Order (planeIndex (x+z) P - planeIndex (x+z) Q) 5 :=
  plane_order hp hb (h.plane_order_on hb h₂ hg hl hm hs) _

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
