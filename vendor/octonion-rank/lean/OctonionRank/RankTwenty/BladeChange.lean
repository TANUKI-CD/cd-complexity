module

public import OctonionRank.RankTwenty.SwitchUnique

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

variable {D : X → Three → Vec 8 F}

theorem regular_reverse (hq : RegV B o z q)
    (hn : ∀ t, NullFlag (W t) (p t) (q t)) (hi : ∀ t, BasisOn (W t) (A t))
    (ht : ∀ t, turn (p t) (A t) = q t)
    (hf : Filtered B steps (triple u v w) A) :
    RegV B o (u+v+w-z) p := by
  obtain ⟨D,hD,hm⟩ := hf.adapt o
  apply reg_reverse hq (hn o).last.1 hD
  filter_upwards [hm] with t he l
  rw [blade_formula (hn t) ((hi t).move he),turn_triangle (hn t).sing
    ((hi t).mem _) ((hi t).mem _) he,ht]

theorem change_flag (hf : Filtered B steps (triple u v w) A)
    (ht : ∀ y, Triangular F steps (A y) (D y)) :
    Filtered B steps (triple u v w) D := by
  refine ⟨fun y => (ht y).independent (hf.independent y),fun o => ?_⟩
  obtain ⟨L,hL,h⟩ := hf.adapt o
  refine ⟨L,hL,h.mono fun y he i => ?_⟩
  rw [(ht y).span (down_before _ _)]
  simpa using Submodule.sub_mem _ (he i) (ht y i)

theorem volume_change (hn : ∀ t, NullFlag (W t) (p t) (q t)) (hi : ∀ t, BasisOn (W t) (A t))
    (ht : ∀ t, turn (p t) (A t) = q t) (hf : Filtered B steps (triple u v w) A)
    (h : u+v+w = x+z) (hr : (∀ t, RegV B t x p) ∨ (∀ t, RegV B t z q)) :
    Volume B W A p q x z u v w := by
  rcases hr with hp | hq
  · refine ⟨hn,hi,ht,hp,fun o => ?_,h,hf⟩
    have hh := regular_turn (hp o) hn hi hf
    rw [h,add_sub_cancel_left] at hh
    exact hh.congr (Eventually.of_forall ht)
  refine ⟨hn,hi,ht,fun o => ?_,hq,h,hf⟩
  have hh := regular_reverse (hq o) hn hi ht hf
  rwa [h,add_sub_cancel_right] at hh

end Triality

end
end OctonionRank.RankTwenty.Hilbert
