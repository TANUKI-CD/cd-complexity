module

public import OctonionRank.RankTwenty.ExchangeCount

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

open Hilbert.System
variable {C : TwoStep ((B.wide a).wide a) V} {S : Set (Site X E)}
   {d : Degrees ι} {r s : Grid ι}

open TwoStep
variable {R U Z Y W L : X → Submodule F E}
  {K : X → E →ₗ[F] E →ₗ[F] F} {l : List (Degrees ι)}
  {f m : X → Module.Dual F E}


def pairingValue (K : X → E →ₗ[F] E →ₗ[F] F) (y : Site X E) := K y.1.1 y.1.2 y.2

theorem ends_le (i : Bridge B K d R Z U W l) : ∀ t, W t ≤ Z t := by
  induction i with
  | done => exact fun t => le_rfl
  | step hu hy hf hm he tail ih => exact fun t => (hm.le t).trans (ih t)


variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

variable [FiniteDimensional F E]

theorem paired_step (n : C.Nice) (hb : B.Complete)
    (hu : Bundled B U) (hy : Bundled B Y) (hf : CutLine B U L g f)
    (hm : CutLine B Y W (-g-d) m) (he : FactorsThrough K U Y f m)
    (hc : ∀ t, C.Homog (domain U Y) t 0 (period d))
    (hs : C.Square (domain U Y) (pairingValue K)) :
    edgePair d C (domain L Y) = oneSwap (g+d) (edgePair d C (domain U W)) := by
  have hz : C.Square (domain U Y) (first f * second m) :=
    hs.restrict (Set.Subset.refl _) (fun _ h => he _ _ h.1 _ h.2)
  have hl := coord_first a Y hf hu
  have hr := coord_second a U hm hy
  have hh := exchange_closed (D := domain L Y) (H := domain U W) hc hz
    (fun t => (hl t.1.1).vanish t) (fun t => (hr t.1.1).vanish t)
    (fun t h => (hl t.1.1).sub h) (fun t h => (hr t.1.1).sub h)
  exact exchange_pair n hb hh.1 hh.2 (exchange_data n hc hz hl hr)

theorem bridge_edges (n : C.Nice) (hb : B.Complete)
    (i : Bridge B K d R Z U W l)
    (hc : ∀ t, C.Homog (domain U Z) t 0 (period d))
    (hs : C.Square (domain U Z) (pairingValue K)) :
    edgePair d C (domain R Z) = swaps d l (edgePair d C (domain U W)) := by
  induction i with
  | done => rfl
  | @step U L W Y f m g l hu hy hf hm he tail ih =>
    have hl : domain L Z ⊆ domain U Z := fun _ h => ⟨hf.le _ h.1,h.2⟩
    have hr : domain U Y ⊆ domain U Z := fun _ h => ⟨h.1,ends_le tail _ h.2⟩
    have hh := ih (fun t => (hc t).restrict hl) (hs.restrict hl (fun _ _ => rfl))
    rw [hh,swaps,paired_step n hb hu hy hf hm he
      (fun t => (hc t).restrict hr) (hs.restrict hr (fun _ _ => rfl))]

end Board

end
end OctonionRank.RankTwenty.Hilbert
