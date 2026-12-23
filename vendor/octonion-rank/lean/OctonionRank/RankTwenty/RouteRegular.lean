module

public import OctonionRank.RankTwenty.SwitchSlice

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone Board
namespace Tower

open CyclicTest
variable {a b c : Factors F}
variable {t s r : Node F}

open Hilbert.System
variable {X : Type*} {B : Cone F GD X σ} {f g : X → Node F}
  {d e i j : GD} {o : X}

def FrameWeight (B : Cone F GD X σ) (f : X → Node F) (i : GD) :=
  ∃ m, total m = i ∧ ∀ o, Adapted B o (W ∘ foot ∘ f) (frame ∘ foot ∘ f) m

theorem frame_weight {u v w p' q' : GD}
    (h : Volume B (W ∘ foot ∘ f) (frame ∘ foot ∘ f) (p ∘ foot ∘ f) (q ∘ foot ∘ f)
      p' q' u v w) (he : p'+q' = i) : FrameWeight B f i :=
  ⟨_,h.total_eq.trans he,h.adapted⟩

theorem FrameWeight.route (hf : FrameWeight B f i) (hg : FrameWeight B g j)
    (hs : ∀ t, Switch (g t) (f t))
    (hm : RegularMap B (W ∘ foot ∘ g) d (linear ∘ g))
    {T : X → Pack F E}
    (ht : T ∈ fibers B (allMaps E (frame ∘ foot ∘ f)) o e) :
    (fun t => Tower.route (f t) (g t) (T t)) ∈
      fibers B (allMaps E (frame ∘ foot ∘ g)) o (j+(d+(e-i))) := by
  obtain ⟨m,rfl,ha⟩ := hf
  obtain ⟨n,rfl,hb⟩ := hg
  have hh := (ha o).from_section ht
  refine (hb o).to_section (L := fun t => (readMap (frame ∘ foot ∘ f) T t).comp (linear (g t))) ?_
  intro w v hv
  rw [← add_assoc]
  exact hh (u := act (linear ∘ g) v) ⟨hm hv,hv.2.mono fun t h => (hs t).into h⟩

structure Travel (B : Cone F GD X σ) (f g : X → Node F) (d : GD) : Prop where
  switches : ∀ o, Switch (f o) (g o)
  start : FrameWeight B f dp
  finish : FrameWeight B g (nextX dp d)
  direct : RegularMap B (W ∘ foot ∘ f) d (linear ∘ f)
  inverse : RegularMap B (W ∘ foot ∘ g) (-d) (linear ∘ g)

namespace Travel
variable (h : Travel B f g d)
include h

theorem send {T : X → Maps F} (ht : RegV B o e T)
    (hm : ∀ t, T t ∈ collection (Vec 8 F) (frame (f t).1)) :
    RegV B o (e+d+d) (fun t => route (f t) (g t) (T t)) := by
  have hh := (h.start.route h.finish (fun t => (h.switches t).symm) h.inverse
    (T := T) (o := o) (e := e) ⟨ht,Eventually.of_forall hm⟩).1
  rwa [show nextX dp d + (-d+(e-dp)) = e+d+d by unfold nextX; abel] at hh

theorem pull_row {T : X → Row F} (ht : T ∈ fibers B (allMaps F (frame ∘ foot ∘ g)) o e) :
    (fun t => route (g t) (f t) (T t)) ∈
      fibers B (allMaps F (frame ∘ foot ∘ f)) o (e-(d+d)) := by
  have hh := h.finish.route h.start h.switches h.direct ht
  rwa [show dp+(d+(e-nextX dp d)) = e-(d+d) by unfold nextX; abel] at hh

end Travel

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
