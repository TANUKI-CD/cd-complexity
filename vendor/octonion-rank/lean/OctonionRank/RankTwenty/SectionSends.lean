module

public import OctonionRank.RankTwenty.TensorLines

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

open Hilbert.System
variable {H : Type*} [AddCommGroup H] [Module F H]
   {A : System B H} {ψ : X → E →ₗ[F] V} {β : X → V →ₗ[F] H}
   {a b d : Γ}

def Sends (P : System B E) (T : System B V) (x : X) (d : Γ) (φ : X → E →ₗ[F] V) : Prop :=
  ∀ ⦃g u⦄, u ∈ P x g → act φ u ∈ T x (g+d)

namespace Sends

theorem id (P : System B E) (x : X) : Sends P P x 0 (fun _ => LinearMap.id) := by
  intro g u hu; rw [add_zero]; exact hu

theorem zero (P : System B E) (T : System B V) (x : X) (d : Γ) :
    Sends P T x d 0 := by
  intro g u _
  exact Submodule.zero_mem _

theorem scalar (hp : (regular B).OnSet S x d f) (P : System B E) :
    Sends (P.trim S) (P.trim S) x d (scalarOp E f) :=
  fun _ _ hu => trim_scale hp hu

theorem add (hp : Sends P T x d φ) (hq : Sends P T x d ψ) : Sends P T x d (φ+ψ) :=
  fun _ _ hu => Submodule.add_mem _ (hp hu) (hq hu)

theorem neg (hp : Sends P T x d φ) : Sends P T x d (-φ) :=
  fun _ _ hu => Submodule.neg_mem _ (hp hu)

theorem sub (hp : Sends P T x d φ) (hq : Sends P T x d ψ) : Sends P T x d (φ-ψ) :=
  fun _ _ hu => Submodule.sub_mem _ (hp hu) (hq hu)

theorem comp (hq : Sends T A x b β) (hp : Sends P T x a φ) :
    Sends P A x (a+b) (fun y => (β y).comp (φ y)) := by
  intro g u hu
  rw [← add_assoc]
  exact hq (hp hu)

theorem retag (hp : Sends P T x a φ) (he : a = b) : Sends P T x b φ := he ▸ hp

theorem shift (hp : Sends P T x d φ) (e : d+b=a+r) : Sends (P.shift a) (T.shift b) x r φ := by
  intro g u hu
  rw [shift_apply,show g+r-b=g-a+d by
    have : r=d+b-a := (eq_sub_of_add_eq' e.symm); rw [this]; abel]
  exact hp hu

theorem shift_source (hp : Sends P T x d φ) (e : d = a+r) : Sends (P.shift a) T x r φ := by
  simpa only [shift_zero] using hp.shift (a := a) (b := 0) (r := r) (by rw [add_zero,e])

theorem shift_target (hp : Sends P T x d φ) (e : d+b = r) : Sends P (T.shift b) x r φ := by
  simpa only [shift_zero] using hp.shift (a := 0) (b := b) (r := r) (by rw [zero_add,e])

theorem trim (hp : Sends P T x d φ) (S : Set X) :
    Sends (P.trim S) (T.trim S) x d φ := by
  intro g u hu
  obtain ⟨⟨v,hv,he⟩,ho⟩ := mem_trim.mp hu
  refine mem_trim.mpr ⟨⟨_,hp hv,he.mono fun y hy hi => ?_⟩,ho.mono fun y hy hi => ?_⟩
  · rw [act_apply,act_apply,hy hi]
  rw [act_apply,hy hi,map_zero]

theorem restrict (hp : Sends (P.trim S) (T.trim S) x d φ) (hs : D ⊆ S) :
    Sends (P.trim D) (T.trim D) x d φ := by
  simpa only [trim_trim _ hs] using hp.trim D

theorem onSet (hp : Sends (P.trim S) (T.trim S) x d φ) (hu : P.OnSet S x g u) :
    T.OnSet S x (g+d) (act φ u) :=
  (mem_trim.mp (hp hu.trim_mem)).1.congr (Eventually.of_forall fun y hy => by
    rw [act_apply,act_apply,mask_in hy,act_apply])

theorem of_onSet (hp : ∀ ⦃g u⦄, u ∈ P x g → T.OnSet S x (g+d) (act φ u)) :
    Sends (P.trim S) (T.trim S) x d φ := by
  intro g u hu
  obtain ⟨⟨v,hv,he⟩,ho⟩ := mem_trim.mp hu
  exact mem_trim.mpr ⟨(hp hv).congr (he.mono fun y hy hi => by rw [act_apply,act_apply,hy hi]),
    ho.mono fun y hy hi => by rw [act_apply,hy hi,map_zero]⟩

end Sends

end
end OctonionRank.RankTwenty.Hilbert
