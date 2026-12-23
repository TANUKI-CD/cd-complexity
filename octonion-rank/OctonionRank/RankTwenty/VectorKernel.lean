module

public import OctonionRank.RankTwenty.VectorMap

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}

variable {U W : X → Submodule F E} {A : X → Submodule F V} {r : ℕ}

variable {p : X → E →ₗ[F] V} {d : Γ}
open Hilbert.System

theorem fibers_image_kernel (B : Cone F Γ X σ) (U : X → Submodule F E)
    (p : X → E →ₗ[F] V) : (fibers B U).kernel p = fibers B (nulls U p) := by
  ext x g u
  rw [mem_kernel,mem_fibers,mem_fibers,and_assoc]
  simp only [nulls,Submodule.mem_inf,LinearMap.mem_ker,EventuallyEq,eventually_and,act,Pi.zero_apply,
    LinearMap.coe_mk,AddHom.coe_mk]

namespace RegularMap
variable [FiniteDimensional F V] (hp : RegularMap B U d p)
include hp

theorem range (hu : ∀ y, GeneratedAt B U y) (hd : ∀ y, finrank F (images U p y) = r) :
    (fibers B U).range p = (fibers B (images U p)).shift (-d) := by
  ext x g w
  rw [System.mem_range,shift_apply,sub_neg_eq_add]
  constructor
  · rintro ⟨u,hu,he⟩
    apply (fibers B (images U p)).germ _ he
    exact ⟨hp hu,hu.2.mono fun y h => ⟨_,h,rfl⟩⟩
  intro hw
  obtain ⟨u,hu,he,_⟩ := hp.lift hu hd hw
  rw [add_sub_cancel_right] at hu
  exact ⟨u,hu,he⟩

theorem gen_kernel (hu : ∀ y, GeneratedAt B U y)
    (hd : ∀ y, finrank F (images U p y) = r) (x : X) : GeneratedAt B (nulls U p) x := by
  intro a ha
  obtain ⟨u,hu',he⟩ := hu x a ha.1
  have hw : act p u ∈ fibers B (images U p) x (0+d) :=
    ⟨hp hu',hu'.2.mono fun y h => ⟨_,h,rfl⟩⟩
  obtain ⟨v,hv,hv',hz⟩ := hp.lift hu hd hw
  rw [add_sub_cancel_right] at hv
  have hz' : v x = 0 := hz (by change p x (u x) = 0; rw [he]; exact ha.2)
  refine ⟨u-v,?_,by rw [Pi.sub_apply,hz',sub_zero,he]⟩
  rw [← fibers_image_kernel,mem_kernel,map_sub]
  exact ⟨Submodule.sub_mem _ hu' hv,hv'.mono fun y h => sub_eq_zero.mpr h.symm⟩

omit [FiniteDimensional F V] in
theorem gen_image (hu : ∀ y, GeneratedAt B U y) (x : X) {f : X → F}
    (hf : Reg B x (-d) f) (hx : f x = 1) : GeneratedAt B (images U p) x := by
  rintro a ⟨b,hb,rfl⟩
  obtain ⟨u,hu,he⟩ := hu x b hb
  have hv := RegV.smul hf (hp hu)
  rw [zero_add,neg_add_cancel] at hv
  refine ⟨f • act p u,⟨hv,hu.2.mono fun y h => (images U p y).smul_mem (f y) ⟨_,h,rfl⟩⟩,?_⟩
  change f x • p x (u x) = _
  rw [hx,one_smul,he]

end RegularMap

end
end OctonionRank.RankTwenty.Hilbert
