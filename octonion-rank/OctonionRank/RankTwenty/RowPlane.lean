module

public import OctonionRank.RankTwenty.BoardPlane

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


abbrev activeCone (B : Cone F (Degrees ι) X σ) := B.entire (E := Maps F) (mapBasis F)
abbrev planeCone (B : Cone F (Degrees ι) X σ) := (activeCone B).entire (E := Maps F) (mapBasis F)
abbrev WidePoint (X F : Type*) [Field F] := Site X (Cone.Punctured (Maps F))

set_option maxHeartbeats 40000
namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

theorem plane_flag :
    Volume (planeCone B) (W ∘ ground ∘ (bothKeep (E := Maps F))) (A ∘ ground ∘ (bothKeep (E := Maps F)))
      (p ∘ ground ∘ (bothKeep (E := Maps F))) (q ∘ ground ∘ (bothKeep (E := Maps F))) (groundDeg ι x) (groundDeg ι z)
      (groundDeg ι u) (groundDeg ι v) (groundDeg ι w) := by
  have he := h.pull (both_projection (E := Maps F) B (mapBasis F))
  exact he

variable [Finite ι] [DecidableEq ι] [Finite σ] [IsAlgClosed F]

set_option maxHeartbeats 80000 in
theorem plane_order_on (hb : B.Complete) (h₂ : (2:F) ≠ 0) (hg : Generates x z u v)
    (hl : Law a b c) (hm : Floor a b c 10)
    (hS : S ⊆ allPairs A)
    (D : Set (WidePoint X F)) (hd : D ⊆ (bothKeep (E := Maps F)) ⁻¹' support W A a b c S)
    (hc : (planeCone B).Closed D) : Order ((planeCone B).sectionAtSet D).polyIndex 5 := by
  let Z := (Subtype.val : D → WidePoint X F)
  have hc' := full_complete (E := Maps F) hb (mapBasis F)
  have hb' := hc.complete hc'
  have hA := h.plane_flag.along Z
  have hl' (t : D) := (hS (hd t.2).1).1
  have hr' (t : D) := (hS (hd t.2).1).2
  have h₁ := both_first (E := Maps F) B (mapBasis F)
  have h₂' := both_second (E := Maps F) B (mapBasis F)
  have hL := hA.decode (E := Vec 8 F) (T := (firstVec ∘ (bothKeep (E := Maps F))) ∘ Z)
    hl' (fun t => (h₁ (Z t)).along)
  have hM := hA.decode (E := Vec 8 F) (T := (secondVec ∘ (bothKeep (E := Maps F))) ∘ Z)
    hr' (fun t => (h₂' (Z t)).along)
  rw [← map_add] at hL hM
  refine hA.full_order hb' h₂ (six_generators hg (x+z)) hl hm hL hM ?_ ?_ (fun t => (hd t.2).2)
  · intro t
    exact (hA.decode_ne (E := Vec 8 F) (T := (firstVec ∘ (bothKeep (E := Maps F))) ∘ Z) (o := t) (hl' t)).mp
      t.1.1.2.2
  intro t
  exact (hA.decode_ne (E := Vec 8 F) (T := (secondVec ∘ (bothKeep (E := Maps F))) ∘ Z) (o := t) (hr' t)).mp t.1.2.2

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
