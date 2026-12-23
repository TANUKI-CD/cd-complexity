module

public import OctonionRank.RankTwenty.TwoIndex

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
variable {C : TwoStep ((B.wide a).wide a) V} {S : Set (Site X E)}
   {d : Degrees ι} {r s : Grid ι}


variable {ρ : Type*} {I J : Type} [Fintype I] [Fintype J]
  {R : TwoStep ((B.wide a).wide a) (ρ → F)}
  {l : I → Grid ι} {m : J → Grid ι}

def character (d : Degrees ι) (l : I → Grid ι) (m : J → Grid ι) :=
  (∑ j, t (weight d (l j))) - (∑ j, t (weight d (m j)))

theorem tensor_one (P : System ((B.wide a).wide a) (ρ → F)) :
    P.tensor (regular _) = P := by
  refine le_antisymm (tensor_le ?_) ?_
  · intro x g h r hr u hu
    rw [show pureSec r u = u • r by funext y i; exact mul_comm _ _]
    exact P.scale hu hr
  intro x g r hr
  have h := pure_mem hr (show (1 : Site X E → F) ∈ regular _ x 0 from reg_one)
  rw [add_zero] at h
  have he : pureSec r (1 : Site X E → F) = r := by
    funext y i; simp [pureSec,pureVec]
  rwa [he] at h

variable [Fintype ρ] [DecidableEq ρ] [DecidableEq I] [DecidableEq J]

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]


theorem row_index (n : R.Nice) (hb : B.Complete) (hp : LineFactors R.P l)
    (hq : LineFactors R.Q m) (d : Degrees ι) (S : Set (Site X E)) :
    chainIndex d R S = twist (character d l m) (alignedIndex d ((regular ((B.wide a).wide a)).trim S)) := by
  have he := tensor_trim_index n.pc (regular_coherent _) hb hp d S
  have ho := tensor_trim_index n.qc (regular_coherent _) hb hq d S
  rw [tensor_one] at he ho
  rw [chainIndex,character,twist_left_sub,he,ho]

theorem product_index (n : R.Nice) (hc : C.Nice) (hb : B.Complete) (hp : LineFactors R.P l)
    (hq : LineFactors R.Q m) (d : Degrees ι) (S : Set (Site X E)) :
    chainIndex d (R.tensor C (period d)) S =
      twist (character d l m) (chainIndex d C S) := by
  simp only [chainIndex,TwoStep.tensor,prod_trim,trim_shift]
  rw [aligned_prod ((n.pc.tensor hc.pc).trim S) (((n.qc.tensor hc.qc).trim S).shift _) hb,
    aligned_prod ((n.pc.tensor hc.qc).trim S) ((n.qc.tensor hc.pc).trim S) hb,
    period_index ((n.qc.tensor hc.qc).trim S) hb,
    tensor_trim_index n.pc hc.pc hb hp,tensor_trim_index n.qc hc.qc hb hq,
    tensor_trim_index n.pc hc.qc hb hp,tensor_trim_index n.qc hc.pc hb hq,
    character,twist_left_sub,twist_sub,twist_sub]
  abel

end Board

end
end OctonionRank.RankTwenty.Hilbert
