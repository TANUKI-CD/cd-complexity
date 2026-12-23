module

public import OctonionRank.RankTwenty.BoardIndex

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

open Hilbert.System
variable {H : Type*} [AddCommGroup H] [Module F H] {T U : System ((B.wide a).wide a) H}

def wrap (u : Site X E → V) : X → E → E → V := fun x s t => u ((x,s),t)
def flatFn (u : X → E → E → V) : Site X E → V := fun p => u p.1.1 p.1.2 p.2

def atCenter (φ : Site X E → V →ₗ[F] H) (x : X) : (E → E → V) →ₗ[F] (E → E → H) where
  toFun u s t := φ ((x,s),t) (u s t)
  map_add' u v := by funext s t; simp
  map_smul' r u := by funext s t; simp

omit [AddCommGroup V] [Module F V] in
theorem center_eq {u v : Site X E → V} :
    u =ᶠ[((B.wide a).wide a).near ((x,0),0)] v ↔ wrap u =ᶠ[B.near x] wrap v := by
  rw [Cone.curry_eq,Cone.curry_eq]
  rfl

theorem center_range (P : System ((B.wide a).wide a) V) (φ : Site X E → V →ₗ[F] H) :
    center (P.range φ) b c = (center P b c).range (atCenter φ) := by
  apply System.ext
  intro x g w
  rw [mem_center,System.mem_range,System.mem_range]
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨wrap u,hu,center_eq.mp he⟩
  rintro ⟨v,hv,he⟩
  exact ⟨flatFn v,hv,center_eq.mpr he⟩

theorem center_kernel (P : System ((B.wide a).wide a) V) (φ : Site X E → V →ₗ[F] H) :
    center (P.kernel φ) b c = (center P b c).kernel (atCenter φ) := by
  apply System.ext
  intro x g w
  rw [mem_center,mem_kernel,mem_kernel,center_eq]
  rfl

theorem center_shift (P : System ((B.wide a).wide a) V) (u : Degrees ι) (r s : ℤ) :
    center (P.shift (place u r s)) b c = (center P (b-r) (c-s)).shift u := by
  apply System.ext
  intro x g w
  rw [mem_center,System.shift_apply,place_sub,System.shift_apply,mem_center]

theorem center_le (h : P ≤ Q) : center P b c ≤ center Q b c :=
  fun _ _ _ hu => h _ _ hu

theorem center_comparison {φ : Site X E → V →ₗ[F] H}
    (h : Comparison P Q T U φ ((x,0),0)) :
    Comparison (center P b c) (center Q b c) (center T b c) (center U b c) (atCenter φ) x := by
  refine ⟨fun g u hu => h.maps (place g b c) (flatFn u) hu,
    fun g u hu => h.injects (place g b c) (flatFn u) hu,?_⟩
  intro g w hw
  obtain ⟨v,hv,he⟩ := h.onto (place g b c) (flatFn w) hw
  exact ⟨wrap v,hv,he⟩

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem center_delta {φ : Site X E → V →ₗ[F] H} (hp : P.Coherent) (hq : Q.Coherent)
    (ht : T.Coherent) (hu : U.Coherent) (hb : B.Complete) (hl : Q ≤ P) (hr : U ≤ T)
    (hh : ∀ x, Comparison P Q T U φ ((x,0),0)) :
    (center P b c).delta (center Q b c) = (center T b c).delta (center U b c) :=
  System.comparison (center_coherent hp _ _) (center_coherent hq _ _)
    (center_coherent ht _ _) (center_coherent hu _ _) hb (center_le hl) (center_le hr)
    (S := Set.univ) (fun _ h => (h trivial).elim) (fun _ h => (h trivial).elim)
    (fun x _ => center_comparison (hh x))

end Board

end
end OctonionRank.RankTwenty.Hilbert
