module

public import OctonionRank.RankTwenty.ExchangeComparison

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


open TwoStep
variable {D H : Set (Site X E)} {f m : Site X E → F} {k : Grid ι}

theorem shift_le (h : Q ≤ P) (d : Grid ι) : Q.shift d ≤ P.shift d :=
  fun x g => h x (g-d)

theorem shift_sub (A L : Edge Γ) (g : Γ) (b c : ℤ) :
    Edge.shift (A-L) g b c = Edge.shift A g b c - Edge.shift L g b c := rfl

theorem shift_twice (A : Edge Γ) (g h : Γ) (b c u v : ℤ) :
    Edge.shift (Edge.shift A g b c) h u v = Edge.shift A (h+g) (u+b) (v+c) := by
  apply Prod.ext <;> funext n <;> simp only [Edge.shift,← twist_mul,← t_add,
    Prod.mk_add_mk,sub_sub]

theorem zero_shift (A : Edge Γ) : Edge.shift A 0 0 0 = A := by
  simp [Edge.shift,show ((0:Γ),(0:ℤ)) = 0 from rfl,t_zero,twist_one]


variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]


theorem exchange_index (n : C.Nice) (hb : B.Complete) (hd : C.Closed D r s)
    (hh : C.Closed H r s)
    (e : ∀ x, C.Exchange S D H ((x,0),0) r s k f m) (d : Degrees ι) :
    homology d C D s =
      edges d ((C.flip.cycles H).shift k) - edges d ((C.flip.boundaries H r).shift k) := by
  have hn := n.links S k f
  have hm := n.trivialLinks S D k s f
  have he := edges_comparison hn hm (n.cycles D) (n.boundaries D s) hb
    inf_le_left hd.le (fun x => (e x).compare_first) d
  have he' := edges_comparison hn hm ((n.flip.cycles H).shift k)
    ((n.flip.boundaries H r).shift k) hb inf_le_left (shift_le hh.flip.le k)
    (fun x => (e x).compare_second) d
  exact he.symm.trans he'

theorem exchange_shift (n : C.Nice) (hb : B.Complete) (hd : C.Closed D r s)
    (hh : C.Closed H r s)
    (e : ∀ x, C.Exchange S D H ((x,0),0) r s (place g b c) f m) (d : Degrees ι) :
    homology d C D s =
      Edge.shift (homology d C.flip H r) (g+b • d) b c := by
  rw [exchange_index n hb hd hh e,edges_shift (n.flip.cycles H) hb,
    edges_shift (n.flip.boundaries H r) hb,homology,shift_sub]

end Board

end
end OctonionRank.RankTwenty.Hilbert
