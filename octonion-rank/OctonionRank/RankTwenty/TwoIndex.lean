module

public import OctonionRank.RankTwenty.TwoSupport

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


def period (d : Degrees ι) := place (-d) 1 1

theorem weight_period (d : Degrees ι) : weight d (period d) = 0 := by
  rw [period,weight_place,one_smul,neg_add_cancel,sub_self]; rfl

def chainIndex (d : Degrees ι) (C : TwoStep ((B.wide a).wide a) V) (S : Set (Site X E)) :=
  alignedIndex d (C.P.trim S) - alignedIndex d (C.Q.trim S)

def homology (d : Degrees ι) (C : TwoStep ((B.wide a).wide a) V) (S : Set (Site X E))
    (s : Grid ι) :=
  edges d (C.cycles S) - edges d (C.boundaries S s)

def eulerEdges (d : Degrees ι) (C : TwoStep ((B.wide a).wide a) V) (S : Set (Site X E)) :=
  homology d C S (period d) - homology d C.flip S 0

theorem twist_left_sub (p q : Twists Γ) (T : Index Γ) :
    twist (p-q) T = twist p T - twist q T := by
  apply LinearMap.ext
  intro r
  simp only [twist_apply,sub_mul,map_sub,LinearMap.sub_apply]


variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]


theorem period_index (hp : P.Coherent) (hb : B.Complete) (d : Degrees ι) :
    alignedIndex d (P.shift (period d)) = alignedIndex d P := by
  rw [aligned_shift hp hb,weight_period,t_zero,twist_one]

theorem finite_homology (n : C.Nice) (hb : B.Complete) (d : Degrees ι) (S : Set (Site X E))
    (s : Grid ι) : (homology d C S s).FiniteSum :=
  (finite (n.cycles S) hb d).sub (finite (n.boundaries S s) hb d)

theorem homology_residue (n : C.Nice) (hb : B.Complete) (d : Degrees ι) (S : Set (Site X E))
    (s : Grid ι) : (homology d C S s).residue =
      alignedIndex d (C.cycles S) - alignedIndex d (C.boundaries S s) :=
  aligned_sub (n.cycles S) (n.boundaries S s) hb d

theorem chain_residue (n : C.Nice) (hb : B.Complete) (d : Degrees ι) (S : Set (Site X E)) :
    (eulerEdges d C S).residue = chainIndex d C S := by
  rw [eulerEdges,Edge.residue_sub (finite_homology n hb _ _ _) (finite_homology n.flip hb _ _ _),
    homology_residue n hb,homology_residue n.flip hb,chainIndex,TwoStep.boundaries,
    TwoStep.boundaries,period_index ((n.qc.trim S).range C.q) hb,shift_zero,
    ← aligned_rank (n.pc.trim S) hb d C.p,← aligned_rank (n.qc.trim S) hb d C.q]
  simp only [TwoStep.cycles,TwoStep.flip]
  abel

end Board

end
end OctonionRank.RankTwenty.Hilbert
