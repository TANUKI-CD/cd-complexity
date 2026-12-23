module

public import OctonionRank.RankTwenty.SwitchComparison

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

abbrev Total (H : I → Submodule F E) := {t : I × E // t.2 ∈ H t.1}

def originAt (H : I → Submodule F E) (i : I) : Total H := ⟨(i,0),Submodule.zero_mem _⟩

def layout (e : I → X × Punctured E) (H : I → Submodule F E) (t : Total H) : Site X E :=
  (keep (e t.1.1),t.1.2)

def reversed (e : I → X × Punctured E) (H : I → Submodule F E) (t : Total H) : Site X E :=
  reflectPoint X E (layout e H t)

def verticalSpace (e : I → X × Punctured E) (W : X → Submodule F E) :=
  fun i => W (e i).1

theorem region_layout (he : Region (B.entire a) (aboveSet U) e) (W : X → Submodule F E) :
    Region ((B.wide a).wide a) (domain U W) (layout e (verticalSpace e W)) := by
  have ho := affine_part B a
  refine ⟨fun t => ⟨he.into _,t.2⟩,?_,?_⟩
  · intro t t' hh
    exact Subtype.ext (Prod.ext (he.inj (ho.inj (congrArg Prod.fst hh))) (congrArg (Prod.snd (α := X × E)) hh))
  intro t
  have hh : ∀ᶠ z in (B.wide a).near (keep (e t.1.1)), z.2 ∈ U z.1 →
      z ∈ Set.range (keep ∘ e) := by
    apply ho.germ_iff.mpr
    filter_upwards [he.around t.1.1] with y hy hy'
    obtain ⟨i,rfl⟩ := hy hy'
    exact ⟨i,rfl⟩
  have ht := (B.wide a).extend_base a (Prod.fst : Site X E → X × E) Prod.snd
  filter_upwards [(ht.tendsto (layout e (verticalSpace e W) t)).eventually hh] with z hz hz'
  obtain ⟨i,hi⟩ := hz hz'.1
  have hi' : z.2 ∈ W (e i).1 := by
    rw [show (e i).1 = z.1.1 from congrArg Prod.fst hi]
    exact hz'.2
  exact ⟨⟨(i,z.2),hi'⟩,Prod.ext hi rfl⟩

theorem region_reversed (he : Region (B.entire a) (aboveSet U) e) (W : X → Submodule F E) :
    Region ((B.wide a).wide a) (domain W U) (reversed e (verticalSpace e W)) := by
  have h := region_layout he W
  refine ⟨fun t => ⟨t.2,he.into _⟩,fun _ _ he => h.inj ((reflectPoint X E).injective he),?_⟩
  intro t
  have ht := (reflect_board B a).forward.tendsto (reversed e (verticalSpace e W) t)
  filter_upwards [ht.eventually (h.around t)] with y hy hm
  obtain ⟨z,hz⟩ := hy ⟨hm.2,hm.1⟩
  exact ⟨z,congrArg (reflectPoint X E) hz⟩

end Board

end
end OctonionRank.RankTwenty.Hilbert
