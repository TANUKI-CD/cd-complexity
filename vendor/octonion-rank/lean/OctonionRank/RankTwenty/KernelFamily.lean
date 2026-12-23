module

public import OctonionRank.RankTwenty.KernelPerfect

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

theorem next_family (hp : ∀ y, Point (p y)) (hr : ∀ y, RegV B y x p) :
    Family B (nextKernel ∘ p) 4 :=
  family_kernel (p := fun y => zornLeft (p y))
    (fun y a => (hr y).linear (zornRight a)) (fun y => next_dim (hp y))

theorem prev_family (hp : ∀ y, Point (p y)) (hr : ∀ y, RegV B y x p) :
    Family B (prevKernel ∘ p) 4 :=
  family_kernel (p := fun y => zornRight (p y))
    (fun y a => (hr y).linear (zornLeft a)) (fun y => prev_dim (hp y))

theorem on_sub {a : X → Vec 8 F} (h : ∀ y, U y ≤ V y) (ha : a ∈ fibers B U o x) :
    a ∈ fibers B V o x := ⟨ha.1,ha.2.mono fun y hy => h y hy⟩

theorem regular_pair (hp : ∀ y, Point (p y)) (hr : ∀ y, RegV B y x p)
    (hu : ∀ y, U y ≤ prevKernel (p y)) :
    PairRegular B (beta ∘ p) U (nextKernel ∘ p) x := by
  intro y g h a b ha hb
  exact regular_beta hp (hr y) (on_sub (V := prevKernel ∘ p) hu ha) hb

theorem regular_flip (hp : ∀ y, Point (p y)) (hr : ∀ y, RegV B y x p)
    (hu : ∀ y, U y ≤ nextKernel (p y)) :
    PairRegular B (fun y => (beta (p y)).flip) U (prevKernel ∘ p) x := by
  intro y g h a b ha hb
  rw [add_comm]
  exact regular_beta hp (hr y) hb (on_sub (V := nextKernel ∘ p) hu ha)

theorem extend_polar [Fintype ρ] {D : ρ → Degrees ι} (h : HasLines B W D)
    (hs : ∀ y, Singular (W y)) (hd : ∀ y, finrank F (W y) = 4) :
    HasLines B (fun _ => (⊤ : Space F)) (twice D) :=
  h.pair h (constant_pair _ _ _ zornPolarForm) (fun y => perfect_polar (hs y) (hd y))
    (family_flat _).gen

structure Geometry (B : Cone F (Degrees ι) X σ) (W : X → Space F) (p q : X → Vec 8 F)
    (x z u v w : Degrees ι) : Prop where
  flag : ∀ y, NullFlag (W y) (p y) (q y)
  rp : ∀ y, RegV B y x p
  rq : ∀ y, RegV B y z q
  lines : HasLines B W (triple u v w)

namespace Geometry
variable (e : Geometry B W p q x z u v w)
include e

theorem along (f : Y → X) :
    Geometry (B.along f) (W ∘ f) (p ∘ f) (q ∘ f) x z u v w :=
  ⟨fun _ => e.flag _,fun a => (e.rp (f a)).along,fun a => (e.rq (f a)).along,e.lines.along f⟩

theorem pPoint (o : X) : Point (p o) := (e.flag o).first
theorem qPoint (o : X) : Point (q o) := (e.flag o).last

theorem pLine : HasLines B (ray F p) (one x) := hasLine (fun o => (e.pPoint o).1) e.rp
theorem qLine : HasLines B (ray F q) (one z) := hasLine (fun o => (e.qPoint o).1) e.rq

theorem p_le (o : X) : ray F p o ≤ prevKernel (q o) :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr (e.flag o).product)

theorem q_le (o : X) : ray F q o ≤ nextKernel (p o) :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr (e.flag o).product)

end Geometry

end Triality

end
end OctonionRank.RankTwenty.Hilbert
