module

public import OctonionRank.RankTwenty.SectionProduct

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

namespace System
variable {a b : X → E × V} {w : X → V}

theorem LocallyFree.prod (hp : P.LocallyFree) (ht : T.LocallyFree) :
    (P.prod T).LocallyFree := by
  intro x
  obtain ⟨ρ,_,⟨p⟩⟩ := hp x
  obtain ⟨τ,_,⟨q⟩⟩ := ht x
  let col : ρ ⊕ τ → X → E × V := Sum.elim
    (fun i y => (p.col i y,0)) (fun j y => (0,q.col j y))
  let read : ρ ⊕ τ → X → Module.Dual F (E × V) := Sum.elim
    (fun i y => (p.read i y).comp (LinearMap.fst F _ _))
    (fun j y => (q.read j y).comp (LinearMap.snd F _ _))
  refine ⟨ρ ⊕ τ,inferInstance,⟨⟨Sum.elim p.deg q.deg,col,read,?_,?_,?_⟩⟩⟩
  · rintro (i|j)
    · exact ⟨p.section_mem i,Submodule.zero_mem _⟩
    exact ⟨Submodule.zero_mem _,q.section_mem j⟩
  · rintro (i|j) g u hu
    · exact p.coeff i hu.1
    exact q.coeff j hu.2
  filter_upwards [p.total,q.total] with y hp hq u
  rw [Fintype.sum_sum_type]
  apply Prod.ext
  · simp [col,read,Prod.fst_sum,hp]
  simp [col,read,Prod.snd_sum,hq]

end System

namespace Board
variable {α : Type*} [DecidableEq ι] {C : Cone F (Degrees ι) X σ}
    {H : Type*} [AddCommGroup H] [Module F H] {a : Basis α F H}
    {P' : System ((C.wide a).wide a) E} {T' : System ((C.wide a).wide a) V}
    [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem aligned_zero (hc : C.Complete) (a : Basis α F H) (E : Type*)
    [AddCommGroup E] [Module F E] (s : Degrees ι) :
    alignedIndex s (System.zero ((C.wide a).wide a) E) = 0 := by
  rw [alignedIndex,edges_zero hc]
  apply index_ext
  rintro ⟨g,n⟩
  rw [Edge.value_residue]
  simp [Edge.term,value]

theorem aligned_prod (hp : P'.Coherent) (ht : T'.Coherent) (hc : C.Complete) (d : Degrees ι) :
    alignedIndex d (P'.prod T') = alignedIndex d P' + alignedIndex d T' := by
  have hh := aligned_rank ht hc d (fun _ => LinearMap.inr F E V)
  rw [System.kernel_inr,aligned_zero hc,add_zero] at hh
  rw [← aligned_rank (hp.prod ht) hc d (fun _ => LinearMap.fst F E V),
    System.range_fst,System.kernel_fst,hh]
end Board

end
end OctonionRank.RankTwenty.Hilbert
