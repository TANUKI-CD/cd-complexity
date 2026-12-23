module

public import OctonionRank.RankTwenty.BoardCenter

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
  {φ : Site X E → V →ₗ[F] H}

def alignedIndex (d : Degrees ι) (P : System ((B.wide a).wide a) V) :=
  (edges d P).residue

def weight (d : Degrees ι) (u : Grid ι) : Degrees ι × ℤ :=
  ((fun i => u (.inl (.inl i))) + u (.inl (.inr ())) • d,
    u (.inl (.inr ())) - u (.inr ()))

theorem weight_place (d g : Degrees ι) (r s : ℤ) :
    weight d (place g r s) = (g+r • d, r-s) := rfl

theorem grid_cases {φ : Grid ι → Prop} (h : ∀ g b c, φ (place g b c)) (u : Grid ι) : φ u := by
  have hu : u = place (fun i => u (.inl (.inl i))) (u (.inl (.inr ()))) (u (.inr ())) := by
    funext i
    rcases i with ((i|i)|i) <;> rfl
  rw [hu]
  exact h _ _ _

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem edges_shift (hp : P.Coherent) (hb : B.Complete) (d g : Degrees ι) (r s : ℤ) :
    edges d (P.shift (place g r s)) = (edges d P).shift (g+r • d) r s := by
  apply (records (hp.shift _) hb d).eq ((records hp hb d).shift _ _ _)
  intro k b c
  rw [table,center_shift,(center_coherent hp _ _).chi_shift hb,value_shift,table,
    sub_smul]
  congr 1
  abel

theorem aligned_shift (hp : P.Coherent) (hb : B.Complete) (d : Degrees ι) (u : Grid ι) :
    alignedIndex d (P.shift u) = twist (t (weight d u)) (alignedIndex d P) := by
  refine grid_cases (φ := fun u => alignedIndex d (P.shift u) =
    twist (t (weight d u)) (alignedIndex d P)) ?_ u
  intro g r s
  rw [alignedIndex,alignedIndex,edges_shift hp hb,Edge.residue_shift,weight_place]

theorem edges_comparison (hp : P.Coherent) (hq : Q.Coherent)
    (ht : T.Coherent) (hu : U.Coherent) (hb : B.Complete) (hl : Q ≤ P) (hr : U ≤ T)
    (hh : ∀ x, Comparison P Q T U φ ((x,0),0)) (d : Degrees ι) :
    edges d P - edges d Q = edges d T - edges d U := by
  apply ((records hp hb d).sub (records hq hb d)).eq ((records ht hb d).sub (records hu hb d))
  intro g b c
  exact congrArg (fun S => value S (g-b • d))
    (center_delta (b := b) (c := c) hp hq ht hu hb hl hr hh)

theorem aligned_rank (hp : P.Coherent) (hb : B.Complete) (d : Degrees ι)
    (φ : Site X E → V →ₗ[F] H) :
    alignedIndex d (P.range φ) + alignedIndex d (P.kernel φ) = alignedIndex d P := by
  have he : edges d P - edges d (P.kernel φ) = edges d (P.range φ) := by
    apply ((records hp hb d).sub (records (hp.kernel _) hb d)).eq (records (hp.range _) hb d)
    intro g b c
    change value ((center P b c).chi - (center (P.kernel φ) b c).chi) _ =
      value (center (P.range φ) b c).chi (g-b • d)
    rw [center_range,center_kernel,← (center_coherent hp b c).rank hb (atCenter φ),
      add_sub_cancel_right]
  unfold alignedIndex
  rw [← he,Edge.residue_sub (finite hp hb _) (finite (hp.kernel _) hb _),sub_add_cancel]

theorem aligned_sub (hp : P.Coherent) (hq : Q.Coherent) (hb : B.Complete) (d : Degrees ι) :
    (edges d P - edges d Q).residue = alignedIndex d P - alignedIndex d Q :=
  Edge.residue_sub (finite hp hb d) (finite hq hb d)

end Board

end
end OctonionRank.RankTwenty.Hilbert
