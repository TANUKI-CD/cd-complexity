module

public import OctonionRank.RankTwenty.EdgeBase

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

def SameOn (B : Cone F Γ X σ) (x : X) (S : Set X) (u v : X → E) :=
  ∀ᶠ y in B.near x, y ∈ S → u y = v y

def Off (B : Cone F Γ X σ) (x : X) (S : Set X) (u : X → E) :=
  ∀ᶠ y in B.near x, y ∉ S → u y = 0

def mask (S : Set X) (E : Type*) [AddCommGroup E] [Module F E] (x : X) : E →ₗ[F] E := by
  classical
  exact if x ∈ S then LinearMap.id else 0

@[simp] theorem mask_in (hx : x ∈ S) (a : E) : mask (F := F) S E x a = a := by
  simp [mask,hx]

@[simp] theorem mask_out (hx : x ∉ S) (a : E) : mask (F := F) S E x a = 0 := by
  simp [mask,hx]

namespace System

def trim (P : System B E) (S : Set X) := P.range (mask S E)

def OnSet (P : System B E) (S : Set X) (x : X) (g : Γ) (u : X → E) : Prop :=
  ∃ v ∈ P x g, SameOn B x S v u

theorem mem_trim :
    u ∈ P.trim S x g ↔ P.OnSet S x g u ∧ Off B x S u := by
  rw [trim,System.mem_range]
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨⟨_,hv,he.mono fun y hy hy' => by rw [← hy,act_apply,mask_in hy']⟩,
      he.mono fun y hy hy' => by rw [← hy,act_apply,mask_out hy']⟩
  rintro ⟨⟨v,hv,he⟩,h⟩
  refine ⟨_,hv,?_⟩
  filter_upwards [he,h] with y hy hz
  by_cases hi : y ∈ S
  · rw [act_apply,mask_in hi,hy hi]
  rw [act_apply,mask_out hi,hz hi]

theorem trim_mem (hu : u ∈ P x g) :
    act (mask (F := F) S E) u ∈ P.trim S x g := P.range_maps _ x g _ hu

theorem Coherent.trim (hp : P.Coherent) (S : Set X) : (P.trim S).Coherent := hp.range _

theorem trim_shift (P : System B E) (S : Set X) (r : Γ) :
    (P.shift r).trim S = (P.trim S).shift r := by rw [trim,trim,range_shift]

theorem trim_trim (P : System B E) (hs : D ⊆ S) : (P.trim S).trim D = P.trim D := by
  apply System.ext
  intro x g u
  rw [mem_trim,mem_trim (P := P)]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨⟨w,hw,he⟩,_⟩ := mem_trim.mp hv
    exact ⟨w,hw,(he.and h).mono fun y hy hi => (hy.1 (hs hi)).trans (hy.2 hi)⟩
  rintro ⟨v,hv,h⟩
  exact ⟨_,trim_mem (S := S) hv,h.mono fun y hy hi => by rw [act_apply,mask_in (hs hi),hy hi]⟩

theorem OnSet.of_mem (hu : u ∈ P x g) : P.OnSet S x g u :=
  ⟨_,hu,Eventually.of_forall fun _ _ => rfl⟩

theorem OnSet.congr (hu : P.OnSet S x g u) (he : SameOn B x S u v) : P.OnSet S x g v := by
  obtain ⟨w,hw,h⟩ := hu
  exact ⟨_,hw,(h.and he).mono fun y hy hi => (hy.1 hi).trans (hy.2 hi)⟩

theorem OnSet.subset (hu : P.OnSet S x g u) (hs : D ⊆ S) : P.OnSet D x g u := by
  obtain ⟨w,hw,h⟩ := hu
  exact ⟨_,hw,h.mono fun y hy hi => hy (hs hi)⟩

theorem OnSet.add (hu : P.OnSet S x g u) (hv : P.OnSet S x g v) : P.OnSet S x g (u+v) := by
  obtain ⟨w,hw,h⟩ := hu
  obtain ⟨z,hz,k⟩ := hv
  exact ⟨_,Submodule.add_mem _ hw hz,(h.and k).mono fun y hy hi =>
    congrArg₂ (· + ·) (hy.1 hi) (hy.2 hi)⟩

theorem OnSet.smul (hf : (regular B).OnSet S x h f) (hu : P.OnSet S x g u) :
    P.OnSet S x (g+h) (f • u) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hu
  exact ⟨_,P.scale (show Reg B x h p from hp) hv,(he.and he').mono fun y hy hi =>
    congrArg₂ (· • ·) (hy.1 hi) (hy.2 hi)⟩

theorem OnSet.trim_mem (hu : P.OnSet S x g u) :
    act (mask (F := F) S E) u ∈ P.trim S x g :=
  mem_trim.mpr ⟨hu.congr (Eventually.of_forall fun _ hi => (mask_in hi _).symm),
    Eventually.of_forall fun _ hi => mask_out hi _⟩

theorem trim_scale (hf : (regular B).OnSet S x h f) (hu : u ∈ P.trim S x g) :
    f • u ∈ P.trim S x (g+h) := by
  obtain ⟨ha,hb⟩ := mem_trim.mp hu
  exact mem_trim.mpr ⟨hf.smul ha,hb.mono fun y hy hi => by change f y • u y = 0; rw [hy hi,smul_zero]⟩

end System

end
end OctonionRank.RankTwenty.Hilbert
