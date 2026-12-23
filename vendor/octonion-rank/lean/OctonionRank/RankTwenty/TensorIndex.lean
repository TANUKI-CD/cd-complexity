module

public import OctonionRank.RankTwenty.TensorPieces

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
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {P₀ : System ((B.wide a).wide a) (ρ → F)} {d : I → Grid ι}
    {q : I → ℤ} {L : I → Site X E → Module.Dual F (ρ → F)} {G : Finset I}

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem columns_index (hp : P₀.Coherent) (hq : Q.Coherent) (hb : B.Complete)
    (e : FlagFrame P₀ q d L) (g : Degrees ι) (hs : Down q G) :
    alignedIndex g (columns P₀ Q L G) =
      twist (∑ j ∈ G, t (weight g (d j))) (alignedIndex g Q) := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with rfl|h
    · rw [e.columns_empty,aligned_zero hb,Finset.sum_empty,twist_left_zero]
    obtain ⟨j,hj,hm⟩ := G.exists_max_image q h
    rw [← aligned_rank (columns_coherent hp hq L G) hb g (fun y => Tensor.read V (L j y)),
      e.columns_range Q hs hj hm,columns_kernel,aligned_shift hq hb,
      ih (G.erase j) (Finset.erase_ssubset hj) (hs.erase hm),
      ← twist_left_add,Finset.add_sum_erase G (fun j => t (weight g (d j))) hj]

theorem aligned_tensor (hp : P₀.Coherent) (hq : Q.Coherent) (hb : B.Complete)
    (e : LineFactors P₀ d) (g : Degrees ι) :
    alignedIndex g (P₀.tensor Q) = twist (∑ j, t (weight g (d j))) (alignedIndex g Q) := by
  obtain ⟨q,L,he⟩ := e
  rw [← columns_full P₀ Q L]
  exact columns_index hp hq hb he g (by rw [Finset.coe_univ]; exact down_univ _)

theorem tensor_trim_index (hp : P₀.Coherent) (hq : Q.Coherent) (hb : B.Complete)
    (e : LineFactors P₀ d) (g : Degrees ι) (S : Set (Site X E)) :
    alignedIndex g ((P₀.tensor Q).trim S) =
      twist (∑ j, t (weight g (d j))) (alignedIndex g (Q.trim S)) := by
  rw [tensor_trim]
  exact aligned_tensor hp (hq.trim S) hb e g

end Board

end
end OctonionRank.RankTwenty.Hilbert
