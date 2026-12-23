module

public import OctonionRank.RankTwenty.BoardEvaluation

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

variable {L K : List (Degrees ι)}


open Triality Initial
variable {x₀ z u v w : Degrees ι}

theorem all_products (hl : InnerList x₀ z u v w L) (hk : Enumerates K (universalD x₀ z u v w))
    (hd : u+v+w=x₀+z) :
    leftCuts (x₀+z) L * rightCuts K = varProduct (line (x₀,(0:ℤ))) (line (z,0))
      (line (u,0)) (line (v,0)) (line (w,0)) (line (0,1)) := by
  have he := coordinates_product (Edge.incl _) (0,1) hl hk hd
  have h₁ (g : Degrees ι) : (0,(1:ℤ)) + Edge.incl _ g = (g,1) := by simp [Edge.incl]
  have h₂ (g : Degrees ι) : (0,(1:ℤ)) - Edge.incl _ g = (-g,1) := by simp [Edge.incl]
  simp only [h₁,h₂] at he
  exact he

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem free_index [FiniteDimensional F E] (hb : B.Complete) (a : Basis α F E)
    (h : ExactCuts B U (fun _ => ⊥) L) (hu : Bundled B U)
    (k : ExactCuts B W (fun _ => ⊥) K) (hw : Bundled B W)
    (hl : InnerList x₀ z u v w L) (hk : Enumerates K (universalD x₀ z u v w))
    (hd : u+v+w=x₀+z)
    (ht : Leading.Fixed (twist (pointTest x₀ z u v) B.polyIndex) 2)
    (hg : Generates x₀ z u v) (hs : OnBase (alignedIndex (x₀+z) (free B a U W)) x₀ z u v w) :
    FreeIndex (alignedIndex (x₀+z) (free B a U W)) (x₀,0) (z,0) (u,0) (v,0) (w,0) (0,1) := by
  refine ⟨hs,aligned_poly (free_coherent _ _ _ _) hb _,hg.extra,?_,?_⟩
  · rw [← all_products hl hk hd]
    exact vanish hb a _ h hu k hw
  exact evaluate_free hb a _ h hu k hw (inner_length hl) (by rw [hk.length]; simp [Three])
    ht hg hs

end Board

end
end OctonionRank.RankTwenty.Hilbert
