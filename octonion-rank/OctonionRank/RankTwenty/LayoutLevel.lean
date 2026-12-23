module

public import OctonionRank.RankTwenty.LayoutGerm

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
variable {I : Type*} {e : I → X × Punctured E}
    {i : I} {d : Degrees (More ι)} {n : ℤ} {u : I → E → V} {H : I → Submodule F E}

theorem pull_near {p : Site X E → Prop}
    (hp : ∀ᶠ t in ((B.wide a).wide a).near (keep (e i),0), p t) :
    ∀ᶠ y in ((B.entire a).along e).near i, ∀ v, p (keep (e y),v) :=
  ((B.entire a).tendsto_along e i).eventually
    ((affine_part B a).germ_iff.mp (near_zero_iff.mp hp))

theorem level_layout (hp : P.Confined (domain U W)) :
    u ∈ (P.fixed n).live.induce e i d ↔
      Vanishes ((B.entire a).along e) (verticalSpace e W) i u ∧
      restrictFiber (verticalSpace e W) u ∈
        P.induce (layout e (verticalSpace e W)) (originAt _ i) (enlarge _ (d,n)) := by
  rw [mem_level,mem_induce]
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨?_,w,hw,near_layout.mpr (he.mono fun _ h v _ => h v)⟩
    filter_upwards [he,pull_near (e := e) (i := i) (hp hw)] with y hy hh v hv
    exact (hy v).symm.trans (hh v (fun h => hv h.2))
  rintro ⟨hu,w,hw,he⟩
  refine ⟨w,hw,?_⟩
  filter_upwards [hu,near_layout.mp he,pull_near (e := e) (i := i) (hp hw)] with y hy he' hh v
  by_cases hv : v ∈ verticalSpace e W y
  · exact he' v hv
  exact (hh v (fun h => hv h.2)).trans (hy v hv).symm

theorem induce_reverse :
    restrictFiber H u ∈ (mirror P).induce (layout e H) (originAt _ i) (enlarge _ (d,n)) ↔
      restrictFiber H u ∈ P.induce (reversed e H) (originAt _ i)
        (reflectDegree ι (enlarge _ (d,n))) := by
  rw [mem_induce,mem_induce]
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨_,mem_mirror.mp hw,near_reversed.mpr (near_layout.mp he)⟩
  rintro ⟨w,hw,he⟩
  exact ⟨w ∘ reflectPoint X E,mem_mirror.mpr hw,near_layout.mpr (near_reversed.mp he)⟩

theorem level_reversed (hp : P.Confined (domain W U)) :
    u ∈ ((mirror P).fixed n).live.induce e i d ↔
      Vanishes ((B.entire a).along e) (verticalSpace e W) i u ∧
      restrictFiber (verticalSpace e W) u ∈
        P.induce (reversed e (verticalSpace e W)) (originAt _ i)
          (reflectDegree ι (enlarge _ (d,n))) := by
  rw [level_layout (confined_mirror hp),induce_reverse]

end Board

end
end OctonionRank.RankTwenty.Hilbert
