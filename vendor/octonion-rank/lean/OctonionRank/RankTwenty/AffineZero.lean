module

public import OctonionRank.RankTwenty.CoordinateProduct

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter
variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {n : ℤ}
  {M : Pieces F (Degrees (More ι)) (X × E → V)}
  {P Q : System (B.wide a) V}
  {u v : X → E → V}

theorem Cone.zero_denominator {D : Degrees (More ι)} {p : X × E → F}
    (hp : p ∈ (B.wide a).forms D) (hx : p (x,0) ≠ 0) :
    ∃ h q, q ∈ B.forms h ∧ q x ≠ 0 ∧ D = baseDeg ι h ∧ p = q ∘ Prod.fst := by
  have hz : vertical ι D = 0 := by
    by_contra hn
    exact hx (powers_at_zero (fiber_form hp x) hn)
  have hh : D = baseDeg ι (replace 0 D) := by
    rw [show replace 0 D = (fun j => D (.inl j)) + vertical ι D • (0 : Degrees ι) from rfl,
      smul_zero,add_zero]
    funext i
    cases i with
    | inl => rfl
    | inr => exact hz
  refine ⟨_,_,section_form hp (h := 0) (u := fun _ => 0)
    (fun l => by simpa using (B.constant (0:F))),hx,hh,?_⟩
  funext y
  have ht := fiber_form hp y.1
  rw [hz] at ht
  exact powers_degree_zero ht y.2 0

theorem Cone.near_zero_iff {p : X × E → Prop} :
    (∀ᶠ y in (B.wide a).near (x,0), p y) ↔ ∀ᶠ y in B.near x, ∀ e, p (y,e) := by
  constructor
  · rintro ⟨d,f,hf,hx,hh⟩
    obtain ⟨h,q,hq,hy,rfl,rfl⟩ := zero_denominator hf hx
    exact ⟨h,q,hq,hy,fun y he e => hh _ he⟩
  intro h
  exact ((B.extend_base a Prod.fst Prod.snd).tendsto (x,0)).eventually h |>.mono
    fun y hy => hy y.2

omit [AddCommGroup V] [Module F V] in
theorem Cone.curry_eq {s t : X × E → V} :
    s =ᶠ[(B.wide a).near (x,0)] t ↔ Function.curry s =ᶠ[B.near x] Function.curry t := by
  rw [EventuallyEq,near_zero_iff]
  exact ⟨fun h => h.mono fun _ hy => funext hy,fun h =>
    h.mono fun _ hy => congrFun hy⟩

namespace System

def fixed (P : System (B.wide a) V) (n : ℤ) : System B (E → V) where
  atGrade x g := {
    carrier := {u | Function.uncurry u ∈ P (x,0) (Hilbert.enlarge ι (g,n))}
    zero_mem' := Submodule.zero_mem _
    add_mem' := fun hu hv => Submodule.add_mem _ hu hv
    smul_mem' := fun r _ hu => Submodule.smul_mem _ r hu }
  scale := by
    intro x g h f u hf hu
    have hs := P.scale ((B.extend_base a Prod.fst Prod.snd).reg (y := (x,0)) hf) hu
    change Function.uncurry (f • u) ∈ P (x,0) (Hilbert.enlarge ι (g+h,n))
    rwa [show Hilbert.enlarge ι (g+h,n) = Hilbert.enlarge ι (g,n)+baseDeg ι h by
      change _ = _ + Hilbert.enlarge ι (h,0)
      rw [← map_add,Prod.mk_add_mk,add_zero]]
  germ := fun hu he => P.germ hu (Cone.curry_eq.mpr he)

theorem mem_fixed :
    u ∈ P.fixed n x g ↔ Function.uncurry u ∈ P (x,0) (Hilbert.enlarge ι (g,n)) := Iff.rfl

end System

end
end OctonionRank.RankTwenty.Hilbert
