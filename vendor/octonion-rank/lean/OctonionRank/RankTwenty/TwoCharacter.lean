module

public import OctonionRank.RankTwenty.TwoNineteen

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


open TwoStep Triality
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {C : Labels → TwoStep ((B.wide a).wide a) (Vec 3 F)}
  {l : I → Grid ι} {m : J → Grid ι}

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]


theorem combine_index (n : ∀ i, (C i).Nice) (hb : B.Complete)
    (hp : ∀ i, LineFactors (C i).P l) (hq : ∀ i, LineFactors (C i).Q m)
    (d : Degrees ι) (S : Set (Site X E)) (i : Labels) (L : List Labels) :
    chainIndex d (combine C (period d) i L) S =
      twist ((character d l m)^(L.length+1)) (alignedIndex d ((regular ((B.wide a).wide a)).trim S)) := by
  induction L generalizing i with
  | nil =>
    conv_rhs => rw [List.length_nil,pow_one]
    exact row_index (n i) hb (hp i) (hq i) d S
  | cons j L ih =>
    have he := product_index (n i) (combine_nice n (period d) j L) hb (hp i) (hq i) d S
    rw [ih,← twist_mul,← pow_succ'] at he
    exact he

theorem nineteen_index (n : ∀ i, (C i).Nice) (hb : B.Complete)
    (hp : ∀ i, LineFactors (C i).P l) (hq : ∀ i, LineFactors (C i).Q m)
    (d : Degrees ι) (S : Set (Site X E)) :
    chainIndex d (nineteen C (period d)) S =
      twist ((character d l m)^19) (alignedIndex d ((regular ((B.wide a).wide a)).trim S)) := by
  have hh := combine_index n hb hp hq d S ordering.1 ordering.2
  rw [count] at hh
  exact hh

end Board

end
end OctonionRank.RankTwenty.Hilbert
