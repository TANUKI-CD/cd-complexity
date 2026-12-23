module

public import OctonionRank.RankTwenty.CoordinateComparison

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
variable {H : Type*} [AddCommGroup H] [Module F H] {T Z : System ((B.wide a).wide a) H}
  {φ : Site X E → V →ₗ[F] H}

theorem center_zero (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (V : Type*)
    [AddCommGroup V] [Module F V] (b c : ℤ) :
    center (zero ((B.wide a).wide a) V) b c = zero B (E → E → V) := by
  apply System.ext
  intro x g u
  exact center_eq (u := flatFn u) (v := 0)

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem edges_zero (hb : B.Complete) (a : Basis α F E) (V : Type*)
    [AddCommGroup V] [Module F V] (d : Degrees ι) :
    edges d (zero ((B.wide a).wide a) V) = 0 := by
  have hh : Edge.Records (0 : Edge (Degrees ι)) 0 :=
    ⟨fun _ => ⟨⟨0,Order.zero _⟩,Eventually.of_forall fun _ _ => rfl⟩,
      fun _ => ⟨⟨0,Order.zero _⟩,Eventually.of_forall fun _ _ => rfl⟩⟩
  apply (records (zero_coherent _) hb d).eq hh
  intro g b c
  rw [table,center_zero,chi_zero hb]
  rfl

theorem aligned_iso (hp : P.Coherent) (ht : T.Coherent) (hb : B.Complete)
    (hh : ∀ x, Comparison P (zero _ _) T (zero _ _) φ ((x,0),0)) (d : Degrees ι) :
    alignedIndex d P = alignedIndex d T := by
  have h := edges_comparison hp (zero_coherent _) ht (zero_coherent _) hb
    (System.zero_le _) (System.zero_le _) hh d
  rw [edges_zero hb,edges_zero hb,sub_zero,sub_zero] at h
  exact congrArg Edge.residue h

theorem delete (hp : P.Coherent) (ht : P.LocallyFree) (hb : B.Complete)
    (hh : ∀ x, Coordinate ((B.wide a).wide a) ((x,0),0) S D k l) (hs : D ⊆ S)
    (d : Degrees ι) :
    twist (gap (weight d k)) (alignedIndex d (P.trim S)) = alignedIndex d (P.trim D) := by
  have he := aligned_iso ((hp.trim S).shift k) ((hp.trim S).kernel (mask D V)) hb
    (fun x => (hh x).comparison ht) d
  rw [aligned_shift (hp.trim S) hb] at he
  rw [twist_gap,he,← aligned_rank (hp.trim S) hb d (mask D V),add_sub_cancel_right]
  rw [← trim_trim P hs]
  rfl

theorem delete_first [FiniteDimensional F E] (hp : P.Coherent) (ht : P.LocallyFree)
    (hb : B.Complete) (hf : CutLine B U R g f) (hu : Bundled B U) (d : Degrees ι) :
    twist (gap (g+d,(1:ℤ))) (alignedIndex d (P.trim (domain U W))) =
      alignedIndex d (P.trim (domain R W)) := by
  simpa only [weight_place,one_smul,sub_zero] using
    delete hp ht hb (coord_first a W hf hu) (fun p h => ⟨hf.le _ h.1,h.2⟩) d

theorem delete_second [FiniteDimensional F E] (hp : P.Coherent) (ht : P.LocallyFree)
    (hb : B.Complete) (hm : CutLine B W Y g m) (hw : Bundled B W) (d : Degrees ι) :
    twist (gap (g,(-1:ℤ))) (alignedIndex d (P.trim (domain U W))) =
      alignedIndex d (P.trim (domain U Y)) := by
  simpa only [weight_place,zero_smul,add_zero,zero_sub] using
    delete hp ht hb (coord_second a U hm hw) (fun p h => ⟨h.1,hm.le _ h.2⟩) d

end Board

end
end OctonionRank.RankTwenty.Hilbert
