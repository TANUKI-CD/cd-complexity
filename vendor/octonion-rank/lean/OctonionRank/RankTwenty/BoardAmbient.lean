module

public import OctonionRank.RankTwenty.RowWeights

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


def ground (y : Site X E) := y.1.1
def firstVec (y : Site X E) := y.1.2
def secondVec (y : Site X E) := y.2

def groundDeg (ι : Type*) := (baseDeg (More ι)).comp (baseDeg ι)

theorem ground_deg (g : Degrees ι) : groundDeg ι g = place g 0 0 := rfl

theorem projection (B : Cone F (Degrees ι) X σ) (a : Basis α F E) :
    Projection B ((B.wide a).wide a) ground
      (fun i => Sum.inl (Sum.inl i)) (groundDeg ι) := ⟨fun _ => rfl,fun _ => rfl⟩

variable [Finite α]

theorem first_regular (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (y : Site X E) :
    RegV ((B.wide a).wide a) y (place 0 1 0) firstVec := by
  have hh := (B.wide a).extend_base a (Prod.fst : (X × E) × E → X × E) Prod.snd
  exact hh.vector (B.extend_vector a Prod.fst Prod.snd y.1)

theorem second_regular (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (y : Site X E) :
    RegV ((B.wide a).wide a) y (place 0 0 1) secondVec := by
  have he : place (0 : Degrees ι) 0 1 = fiberDeg (More ι) := by
    rw [place,show (0,0) = (0 : Degrees ι × ℤ) from rfl,map_zero]
    rfl
  rw [he]
  exact (B.wide a).extend_vector a Prod.fst Prod.snd y

theorem domain_closed [FiniteDimensional F E] (a : Basis α F E)
    (hu : Bundled B U) (hw : Bundled B W) :
    ((B.wide a).wide a).Closed (domain U W) := by
  have h := (projection B a).bundled hu
  have h' := (projection B a).bundled hw
  have hl := closed_iff.mp (h.choose_spec.closed_mem (first_regular B a))
  have hr := closed_iff.mp (h'.choose_spec.closed_mem (second_regular B a))
  apply closed_iff.mpr
  intro y hy
  by_cases hp : y.1.2 ∈ U y.1.1
  · exact (hr y (fun h => hy ⟨hp,h⟩)).mono fun _ h hs => h hs.2
  exact (hl y hp).mono fun _ h hs => h hs.1

end Board

end
end OctonionRank.RankTwenty.Hilbert
