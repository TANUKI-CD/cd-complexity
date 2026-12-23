module

public import OctonionRank.RankTwenty.BoardAmbient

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

open Board Hilbert.System Initial
variable {a b c : Factors F}

open TwoStep
variable {R H : X → Submodule F (Maps F)} {S : Set (Site X (Maps F))}


abbrev ambient (B : Cone F (Degrees ι) X σ) := (B.wide (E := Maps F) (mapBasis F)).wide (E := Maps F) (mapBasis F)

def rowChain (B : Cone F (Degrees ι) X σ) (A : X → Three → Vec 8 F)
    (a b c : Factors F) (d : Degrees ι) : TwoStep (ambient B) (roof F) :=
  complex (ambient B) (A ∘ ground) firstVec secondVec a b c (colDegrees d) (offset ι) (period d)

def allPairs (A : X → Three → Vec 8 F) := domain (allMaps (Vec 8 F) A) (allMaps (Vec 8 F) A)

def detSum (A : X → Three → Vec 8 F) (a b c : Factors F) (y : Site X (Maps F)) :=
  kappa (A y.1.1) a b c y.1.2 y.2

def support (W : X → Space F) (A : X → Three → Vec 8 F) (a b c : Factors F)
    (S : Set (Site X (Maps F))) :=
  matchesAt (W ∘ ground) (A ∘ ground) firstVec secondVec a b c S

theorem row_square (B : Cone F (Degrees ι) X σ) (A : X → Three → Vec 8 F)
    (a b c : Factors F) (d : Degrees ι) (S : Set (Site X (Maps F))) :
    (rowChain B A a b c d).Square S (detSum A a b c) :=
  complex_square _ _ _ _ _ _ _ _ _ _ S

set_option maxHeartbeats 50000
namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

theorem ambient_flag :
    Volume (ambient B) (W ∘ ground) (A ∘ ground) (p ∘ ground) (q ∘ ground)
      (place x 0 0) (place z 0 0) (place u 0 0) (place v 0 0) (place w 0 0) :=
  by
    have he := h.pull (projection (E := Maps F) B (mapBasis F))
    exact he

theorem row_factors : LineFactors (rowSystem (ambient B) (A ∘ ground))
    (pairDegree (rootDegrees u v w)) :=
  Triality.row_lines h.ambient_flag.row_lines (fun t => (h.ambient_flag.basis t).independent)

theorem row_nice [Finite σ] (a b c : Factors F) (d : Degrees ι) :
    (rowChain B A a b c d).Nice :=
  complex_nice h.row_factors _ _ _ _ _ _ _ _

variable [DecidableEq ι] [Finite ι]

theorem row_data (hb : B.Complete) :
    RowData (ambient B) (W ∘ ground) (A ∘ ground) firstVec secondVec (allPairs A)
      (rootDegrees u v w) (colDegrees (x+z)) (period (x+z)) := by
  have h' := h.ambient_flag
  have hh := (projection (E := Maps F) B (mapBasis F)).bundled (E := Maps F) (h.maps_family hb).bundled
  have he := first_regular (E := Maps F) B (mapBasis F)
  have hf := second_regular (E := Maps F) B (mapBasis F)
  refine ⟨h'.adapted,hh,?_,col_period h.weight,he,hf,fun _ hh => hh.1,fun _ hh => hh.2⟩
  rw [root_total,h.weight]
  rfl

theorem row_homog (hb : B.Complete) (a b c : Factors F) (hs : S ⊆ allPairs A)
    (t : Site X (Maps F)) : (rowChain B A a b c (x+z)).Homog S t 0 (period (x+z)) :=
  ((h.row_data hb).homog a b c (offset ι) t).restrict hs

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
