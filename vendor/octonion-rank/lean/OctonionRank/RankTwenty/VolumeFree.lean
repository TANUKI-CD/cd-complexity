module

public import OctonionRank.RankTwenty.BoardFreeIndex

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X Y ι ρ : Type*} {B : Cone F (Degrees ι) X σ}
  {p q r : X → Vec 8 F} {W U V : X → Space F}
  {x y z u v w d : Degrees ι} {o : X}

variable {A : X → Three → Vec 8 F} {L M : X → Map8 F} {e : Degrees ι}
open CyclicTest

open Board

def freeSeries {α : Type*} (B : Cone F (Degrees ι) X σ) (a : Basis α F E)
    (R S : X → Submodule F E) (d : Degrees ι) :=
  alignedIndex d (free B a R S)

theorem Volume.free_of_cuts [DecidableEq ι] [Finite ι] [Finite σ] [IsAlgClosed F]
    {α : Type*} [Finite α] [FiniteDimensional F E] (a : Basis α F E)
    {R S : X → Submodule F E} {l k : List (Degrees ι)}
    (h : Volume B W A p q x z u v w) (hb : B.Complete)
    (hg : Generates x z u v) (ht : Leading.Fixed (twist (pointTest x z u v) B.polyIndex) 2)
    (hr : Family B R 9) (hs : Family B S 24)
    (hL : InnerList x z u v w l) (hl : ExactCuts B R (fun _ => ⊥) l)
    (hK : Enumerates k (universalD x z u v w)) (hk : ExactCuts B S (fun _ => ⊥) k) :
    FreeIndex (freeSeries B a R S (x+z)) (x,0) (z,0) (u,0) (v,0) (w,0) (0,1) :=
  Board.free_index hb a hl hr.bundled hk hs.bundled hL hK h.weight ht hg
    (h.aligned_spin hb (free_coherent B a R S) _)



def standardSeries [FiniteDimensional F E] (B : Cone F (Degrees ι) X σ)
    (R S : X → Submodule F E) (d : Degrees ι) :=
  freeSeries B (finBasis F E) R S d

theorem Volume.free_by_structure [DecidableEq ι] [Finite ι] [Finite σ] [IsAlgClosed F]
    [FiniteDimensional F E]
    {R S : X → Submodule F E}
    (h : Volume B W A p q x z u v w) (hb : B.Complete)
    (hg : Generates x z u v) (ht : Leading.Fixed (twist (pointTest x z u v) B.polyIndex) 2)
    (hr : Family B R 9) (hs : Family B S 24)
    (hl : ∃ l, NormalList x z u v w l ∧ ExactCuts B S R l ∧
      ∃ k, InnerList x z u v w k ∧ ExactCuts B R (fun _ => ⊥) k)
    (hk : ∃ l, Enumerates l (universalD x z u v w) ∧ ExactCuts B S (fun _ => ⊥) l) :
    FreeIndex (standardSeries B R S (x+z)) (x,0) (z,0) (u,0) (v,0) (w,0) (0,1) := by
  obtain ⟨_,_,_,L,hL,hl⟩ := hl
  obtain ⟨K,hK,hk⟩ := hk
  exact h.free_of_cuts (finBasis F E) hb hg ht hr hs hL hl hK hk

def mapBasis (F : Type*) [Field F] := finBasis F (Maps F)

def freeTerm (B : Cone F (Degrees ι) X σ) (W : X → Space F)
    (A : X → Three → Vec 8 F) (s : Degrees ι) :=
  standardSeries (E := Maps F) B (radicals W A) (allMaps (Vec 8 F) A) s

set_option maxHeartbeats 50000 in
theorem Volume.free_index [DecidableEq ι] [Finite ι] [Finite σ] [IsAlgClosed F]
    (h : Volume B W A p q x z u v w) (hb : B.Complete) (h₂ : (2:F) ≠ 0)
    (hg : Generates x z u v) (ht : Leading.Fixed (twist (pointTest x z u v) B.polyIndex) 2) :
    FreeIndex (standardSeries (E := Maps F) B (radicals W A) (allMaps (Vec 8 F) A) (x+z)) (x,0) (z,0) (u,0) (v,0) (w,0) (0,1) :=
  by
  have he := Volume.free_by_structure (E := Maps F) (R := radicals W A) (S := allMaps (Vec 8 F) A)
    h hb hg ht (h.radical_family hb h₂) (h.maps_family hb) (h.cut hb h₂) (h.cut_all hb)
  exact he

end Triality

end
end OctonionRank.RankTwenty.Hilbert

