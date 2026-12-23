module

public import OctonionRank.RankTwenty.AffineDelete

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter Cone

namespace Board

variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {b c : ℤ}
  {M : Pieces F (Degrees (More (More ι))) ((X × E) × E → V)}
  {P Q : System ((B.wide a).wide a) V}
variable {U W R Y : X → Submodule F E} {f m : X → Module.Dual F E}
  {S D : Set (Site X E)} {k : Grid ι} {l : Site X E → F}

def domain (U W : X → Submodule F E) : Set (Site X E) :=
  {p | p.1.2 ∈ U p.1.1 ∧ p.2 ∈ W p.1.1}

def first (f : X → Module.Dual F E) (p : Site X E) := f p.1.1 p.1.2
def second (m : X → Module.Dual F E) (p : Site X E) := m p.1.1 p.2

theorem coord_second [Finite α] [FiniteDimensional F E] [Infinite F]
    (a : Basis α F E) (U : X → Submodule F E)
    (hm : CutLine B W Y g m) (hw : Bundled B W) (x : X) :
    Coordinate ((B.wide a).wide a) ((x,0),0) (domain U W) (domain U Y)
      (place g 0 1) (second m) :=
  let e := B.extend_base a (Prod.fst : X × E → X) Prod.snd
  (e.cut_line hm hw).coordinate (e.bundled hw) a {p | p.2 ∈ U p.1} (x,0)

theorem swap_near {p : Site X E → Prop}
    (h : ∀ᶠ y in ((B.wide a).wide a).near ((x,0),0), p y) :
    ∀ᶠ y in ((B.wide a).wide a).near ((x,0),0), p (reflectPoint X E y) :=
  ((reflect_board B a).forward.tendsto ((x,0),0)).eventually h

theorem swap_reg {u : Site X E → F}
    (h : Reg ((B.wide a).wide a) ((x,0),0) k u) :
    Reg ((B.wide a).wide a) ((x,0),0) (reflectDegree ι k) (u ∘ reflectPoint X E) :=
  (reflect_board B a).forward.reg h

theorem swap_coord (h : Coordinate ((B.wide a).wide a) ((x,0),0)
    (domain U W) (domain R Y) k l) :
    Coordinate ((B.wide a).wide a) ((x,0),0)
      (domain W U) (domain Y R) (reflectDegree ι k) (l ∘ reflectPoint X E) := by
  obtain ⟨v,hv,he⟩ := h.reg
  refine ⟨fun p hp => (h.sub (a := reflectPoint X E p) hp.symm).symm,
    fun p hp => h.vanish (reflectPoint X E p) hp.symm,
    ⟨_,swap_reg (show Reg _ _ _ v from hv),(swap_near he).mono fun y hy hi => hy hi.symm⟩,?_,?_⟩
  · intro k u hu hz
    have h₁ := h.cancel (swap_reg hu) ((swap_near hz).mono fun y hy hi => hy hi.symm)
    exact (swap_near h₁).mono fun y hy hi => hy hi.symm
  intro k u hu hz
  obtain ⟨q,hq,hh⟩ := h.divide (swap_reg hu)
    ((swap_near hz).mono fun y hy hi => hy hi.symm)
  have hr := swap_reg hq
  rw [map_sub,show reflectDegree ι (reflectDegree ι k) = k from
    (reflectDegree ι).symm_apply_apply k] at hr
  exact ⟨_,hr,(swap_near hh).mono fun y hy hi => hy hi.symm⟩

theorem coord_first [Finite α] [FiniteDimensional F E] [Infinite F]
    (a : Basis α F E) (W : X → Submodule F E)
    (hf : CutLine B U R g f) (hu : Bundled B U) (x : X) :
    Coordinate ((B.wide a).wide a) ((x,0),0) (domain U W) (domain R W)
      (place g 1 0) (first f) := by
  have h := swap_coord (coord_second a W hf hu x)
  rw [reflect_place] at h
  exact h

end Board

end
end OctonionRank.RankTwenty.Hilbert
