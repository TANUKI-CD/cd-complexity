module

public import OctonionRank.RankTwenty.BoardLayout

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

theorem near_layout {p : Total H → Prop} :
    (∀ᶠ z in (((B.wide a).wide a).along (layout e H)).near (originAt H i), p z) ↔
      ∀ᶠ y in ((B.entire a).along e).near i, ∀ v hv, p ⟨(y,v),hv⟩ := by
  have ho := affine_part B a
  rw [Cone.eventually_along,show layout e H (originAt H i) = (keep (e i),0) from rfl,
    near_zero_iff,ho.germ_iff,Cone.eventually_along]
  constructor
  · intro h
    filter_upwards [h] with t ht y hy v hv
    exact ht v ⟨(y,v),hv⟩ (Prod.ext (congrArg keep hy) rfl)
  intro h
  filter_upwards [h] with t ht v z hz
  exact ht z.1.1 (ho.inj (congrArg Prod.fst hz)) z.1.2 z.2

theorem near_reversed {p : Total H → Prop} :
    (∀ᶠ z in (((B.wide a).wide a).along (reversed e H)).near (originAt H i), p z) ↔
      ∀ᶠ y in ((B.entire a).along e).near i, ∀ v hv, p ⟨(y,v),hv⟩ := by
  rw [← near_layout,Cone.eventually_along,Cone.eventually_along]
  have ht := (reflect_board B a).forward
  constructor
  · intro h
    filter_upwards [(ht.tendsto (layout e H (originAt H i))).eventually h] with t hh z hz
    exact hh z (congrArg (reflectPoint X E) hz)
  intro h
  filter_upwards [(ht.tendsto (reversed e H (originAt H i))).eventually h] with t hh z hz
  exact hh z (congrArg (reflectPoint X E) hz)

def restrictFiber (H : I → Submodule F E) (u : I → E → V) (t : Total H) := u t.1.1 t.1.2

def Vanishes {τ : Type*} (C : Cone F Γ I τ) (H : I → Submodule F E) (i : I) (u : I → E → V) :=
  ∀ᶠ y in C.near i, ∀ v, v ∉ H y → u y v = 0

theorem mem_level :
    u ∈ (P.fixed n).live.induce e i d ↔
      ∃ w ∈ P (keep (e i),0) (enlarge _ (d,n)),
        ∀ᶠ y in ((B.entire a).along e).near i, ∀ v, w (keep (e y),v) = u y v := by
  rw [mem_induce]
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,he⟩
    exact ⟨_,mem_fixed.mp hw,he.mono fun _ h => congrFun h⟩
  rintro ⟨w,hw,he⟩
  have hh : Function.curry w ∈ P.fixed n (keep (e i)) d := mem_fixed.mpr hw
  exact ⟨_,mem_active.mpr hh,he.mono fun _ h => funext h⟩

theorem mem_level_rev :
    u ∈ ((mirror P).fixed n).live.induce e i d ↔
      ∃ w ∈ P (reflectPoint X E (keep (e i),0)) (reflectDegree ι (enlarge _ (d,n))),
        ∀ᶠ y in ((B.entire a).along e).near i, ∀ v, w (reflectPoint X E (keep (e y),v)) = u y v := by
  rw [mem_level]
  exact ⟨fun ⟨_,hw,he⟩ => ⟨_,mem_mirror.mp hw,he⟩,
    fun ⟨w,hw,he⟩ => ⟨w ∘ reflectPoint X E,mem_mirror.mpr hw,he⟩⟩

end Board

end
end OctonionRank.RankTwenty.Hilbert
