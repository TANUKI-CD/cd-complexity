module

public import OctonionRank.RankTwenty.TriplePoint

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

structure Joint (B : Cone F (Degrees ι) X σ) (W : X → Space F) (A : X → Three → Vec 8 F)
    (p q r : X → Vec 8 F) (L M : X → Map8 F) (x z y u v w d e : Degrees ι) : Prop extends
    Volume B W A p q x z u v w where
  leftMap : RegularMap B W d L
  rightMap : RegularMap B W e M
  third : ∀ t, RegV B t y r
  point : ∀ t, Tripod (W t) LinearMap.id (L t) (M t) (r t)
  shift : y = nextX x d

theorem Volume.joint (h : Volume B W A p q x z u v w)
    (h₂ : (2:F) ≠ 0) (hl : RegularMap B W d L) (hm : RegularMap B W e M)
    (ht : ∀ t, Triangle (W t) LinearMap.id (L t) (M t)) :
    Joint B W A p q (nextPoint q A L) L M x z (nextX x d) u v w d e := by
  have g := h.rotate hl (fun t => (ht t).ib) (fun t => (ht t).right h₂ (h.flag t))
  exact ⟨h,hl,hm,g.rq,fun t => (ht t).chosen h₂ (h.flag t) (g.flag t),rfl⟩

theorem line_same [Finite ι] [DecidableEq ι] [Finite σ] [IsAlgClosed F] (hb : B.Complete)
    (hp : ∀ t, p t ≠ 0) (hq : ∀ t, q t ≠ 0) (hs : ∀ t, RegV B t x p)
    (ht : ∀ t, RegV B t z q) (he : ∀ t, Submodule.span F {p t} = Submodule.span F {q t}) :
    bundle B.polyIndex x = bundle B.polyIndex z := by
  have hh := hasLine hp hs
  rw [show ray F p = ray F q from funext he] at hh
  apply Units.ext
  simpa only [Fintype.sum_unique,project_t] using hh.same hb (hasLine hq ht)

namespace Joint
variable (h : Joint B W A p q r L M x z y u v w d e)
include h

theorem left_reg (t : X) : RegV B t (y+d) (fun i => L i (r i)) :=
  h.leftMap ⟨h.third t,Eventually.of_forall fun i => (h.point i).vertex⟩

theorem right_reg (t : X) : RegV B t (y+e) (fun i => M i (r i)) :=
  h.rightMap ⟨h.third t,Eventually.of_forall fun i => (h.point i).vertex⟩

theorem moved (t : X) : NullFlag (images W M t) (r t) (L t (r t)) := (h.point t).fc

theorem third_reg (t : X) : RegV B t (nextX x e + z - y) (nextPoint r A M) := by
  have hi : ∀ t, Set.InjOn (M t) (W t : Set (Vec 8 F)) := fun t => (h.point t).ic
  have hh := regular_turn (h.third t) h.moved (h.moved_basis hi)
    (h.moved_flag h.rightMap hi)
  rwa [next_det h.weight,add_comm z] at hh

variable [Finite ι] [DecidableEq ι] [Finite σ] [IsAlgClosed F] (hb : B.Complete)
include hb

theorem first_eq : bundle B.polyIndex (y+d) = bundle B.polyIndex x :=
  line_same hb (fun t => (h.point t).fa.first.1) (fun t => (h.flag t).first.1)
    h.left_reg h.rp (fun t => ((h.point t).lines (h.flag t)).1)

theorem second_eq : bundle B.polyIndex (y+e) = bundle B.polyIndex z :=
  line_same hb (fun t => (h.point t).fa.last.1) (fun t => (h.flag t).last.1)
    h.right_reg h.rq (fun t => ((h.point t).lines (h.flag t)).2)

theorem third_eq : bundle B.polyIndex (nextX x e + z - y) = bundle B.polyIndex x := by
  have hi : ∀ t, Set.InjOn (M t) (W t : Set (Vec 8 F)) := fun t => (h.point t).ic
  have hn (t : X) : NullFlag (images W M t) (r t) (nextPoint r A M t) :=
    turn_flag (h.moved t) (h.moved_basis hi t)
  exact line_same hb (fun t => (hn t).last.1) (fun t => (h.flag t).first.1) h.third_reg h.rp
    (fun t => (hn t).lineC.symm.trans ((h.moved t).lineC.trans
      ((h.point t).lines (h.flag t)).1))

end Joint

end Triality

end
end OctonionRank.RankTwenty.Hilbert
