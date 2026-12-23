module

public import OctonionRank.RankTwenty.RouteDegreeRow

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
variable {X Y τ : Type*} {B : Cone F GD X σ} {C : Cone F GD Y τ} {φ : X → Y}
  {K : GD →+ GD} {f : X → Node F} {g : Y → Node F}
  {d i : GD} {n : Three}

theorem Travel.pull_rows (h : Travel B f (g ∘ φ) d)
    (hr : ∀ y, RegularAt C B φ K y) :
    Pulls φ K (d+d) (fun y => onRows (f y) (g (φ y)))
      (rowSystem C (frame ∘ foot ∘ g)) (rowSystem B (frame ∘ foot ∘ f)) := by
  intro o e u hu
  obtain ⟨T,hT,he⟩ := System.mem_range.mp hu
  have hh : T ∘ φ ∈ fibers B (allMaps F (frame ∘ foot ∘ (g ∘ φ))) o (K e) :=
    ⟨(hr o).vector hT.1,(hr o).tendsto.eventually hT.2⟩
  refine System.mem_range.mpr ⟨_,h.pull_row hh,?_⟩
  filter_upwards [(hr o).tendsto.eventually he,hh.2] with y hy hm
  exact (onRows_values (f y) (g (φ y)) hm).symm.trans (congrArg (onRows (f y) (g (φ y))) hy)

theorem RowShift.pull_even (h : RowShift K d i n) (hr : ∀ y, RegularAt C B φ K y) :
    Pulls φ K i (fun _ => shuffle F n) (diagonal C colWt) (diagonal B colWt) := by
  intro o e u hu
  apply mem_diagonal.mpr
  intro j
  have hh := (hr o).reg (mem_diagonal.mp hu (j+n))
  rwa [map_sub,h.even,show K e - (colWt j+i) = K e - i - colWt j by abel] at hh

def oneMatrix (B : Cone F GD X σ) (f : X → Node F) (M : X → Cols F) :=
  diagram (rowSystem B (frame ∘ foot ∘ f)) (colDegrees (x+z)) (offset I₄) M

theorem Travel.matrix (h : Travel B f (g ∘ φ) d)
    (hr : ∀ y, RegularAt C B φ K y) (hd : RowShift K d i n)
    {M : X → Cols F} {N : Y → Cols F}
    (he : ∀ y j, M y j = onRows (f y) (g (φ y)) (N (φ y) (j+n))) :
    TwoStep.Moves φ K i (fun y => rowChange n (f y) (g (φ y)))
      (oneMatrix C g N) (oneMatrix B f M) :=
  ⟨hd.pull_even hr,((h.pull_rows hr).shift (offset I₄) (offset I₄)).retag hd.odd,
   fun y => expand_shift (he y),fun y => (h.switches y).cofactor (he y)⟩

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
