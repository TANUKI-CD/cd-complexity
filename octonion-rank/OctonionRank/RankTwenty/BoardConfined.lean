module

public import OctonionRank.RankTwenty.SwitchOpen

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

open Hilbert.System

theorem entire_section [DecidableEq ι] [Finite α] [FiniteDimensional F E]
    (hb : B.Complete) (a : Basis α F E) (hu : Bundled B U) :
    ((B.entire a).sectionAtSet (aboveSet U)).Complete := by
  have he : B.over a U = (B.entire a).sectionAtSet (aboveSet U) := by
    unfold over entire sectionAtSet along extend
    congr 1
    funext j
    cases j <;> rfl
  rw [← he]
  exact over_complete hb _ hu.choose_spec

theorem confined_cycles (C : TwoStep ((B.wide a).wide a) V) (S : Set (Site X E)) :
    (C.cycles S).Confined S :=
  fun _ _ _ hu => (mem_trim.mp (TwoStep.mem_cycles.mp hu).1).2

theorem confined_first (h : P.Confined (domain U W)) (n : ℤ) :
    (P.fixed n).live.Confined (aboveSet U) := by
  rintro t g _ ⟨u,hu,rfl⟩
  have he := near_zero_iff.mp (h (mem_fixed.mp hu))
  have ht := ((affine_part B a).germ_iff (y := t)).mp he
  filter_upwards [ht] with y hy hr
  exact funext fun l => hy l fun hl => hr hl.1

theorem confined_mirror (h : P.Confined (domain U W)) :
    (mirror P).Confined (domain W U) := by
  intro t g u hu
  have he := h (mem_mirror.mp hu)
  filter_upwards [((reflect_board B a).forward.tendsto t).eventually he] with y hy hy'
  exact hy fun hh => hy' ⟨hh.2,hh.1⟩

theorem confined_second (h : P.Confined (domain U W)) (n : ℤ) :
    ((mirror P).fixed n).live.Confined (aboveSet W) :=
  confined_first (confined_mirror h) n

end Board

end
end OctonionRank.RankTwenty.Hilbert
