module

public import OctonionRank.RankTwenty.BoardCoordinates

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter Numerical
variable {S D : Set X} {P Q : System B E} {T : System B V} {r : Γ}
  {φ : X → E →ₗ[F] V}

open Hilbert.System

def scalarOp (E : Type*) [AddCommGroup E] [Module F E] (f : X → F) (y : X) : E →ₗ[F] E :=
  f y • LinearMap.id

theorem act_scalar (f : X → F) (u : X → E) : act (scalarOp E f) u = f • u := rfl

theorem System.zero_le (P : System B E) : zero B E ≤ P :=
  fun _ _ _ h => P.germ_zero h

theorem masked_zero : act (mask (F := F) S E) u =ᶠ[B.near x] 0 ↔ SameOn B x S u 0 := by
  constructor
  · intro h
    exact h.mono fun y hy hi => by rw [← hy,act_apply,mask_in hi]
  intro h
  filter_upwards [h] with y hy
  by_cases hi : y ∈ S
  · rw [act_apply,mask_in hi,hy hi]
  exact mask_out hi _

theorem Coordinate.comparison (k : Coordinate B x S D r f) (hp : P.LocallyFree) :
    Comparison ((P.trim S).shift r) (zero B E) ((P.trim S).kernel (mask D E))
      (zero B E) (scalarOp E f) x := by
  constructor
  · intro g u hu
    rw [act_scalar,mem_kernel,masked_zero]
    constructor
    · have h := trim_scale k.reg (show u ∈ P.trim S x (g-r) from hu)
      rwa [sub_add_cancel] at h
    exact Eventually.of_forall fun y hy => by
      change f y • u y = 0
      rw [k.vanish _ hy,zero_smul]
  · intro g u hu
    rw [act_scalar]
    exact ⟨fun he => k.injective hp (g := g-r) hu he,fun he =>
      (show u =ᶠ[B.near x] 0 from he).mono fun y hy => by
        change f y • u y = 0
        rw [hy,Pi.zero_apply,smul_zero]⟩
  intro g w hw
  rw [mem_kernel,masked_zero] at hw
  obtain ⟨v,hv,he⟩ := k.quotient hp hw.1 hw.2
  exact ⟨v,hv,(show w - act (scalarOp E f) v =ᶠ[B.near x] 0 from
    he.mono fun y hy => sub_eq_zero.mpr hy.symm)⟩

end
end OctonionRank.RankTwenty.Hilbert
