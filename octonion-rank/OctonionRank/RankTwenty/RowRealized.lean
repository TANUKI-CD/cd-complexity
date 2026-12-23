module

public import OctonionRank.RankTwenty.RowBoard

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

namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

variable [DecidableEq ι] [Finite ι]


theorem row_closed (hb : B.Complete) (hs : S ⊆ allPairs A)
    (hz : ∀ t ∈ S, detSum A a b c t = 0) :
    (rowChain B A a b c (x+z)).Closed S 0 (period (x+z)) :=
  ⟨h.row_homog hb _ _ _ hs,
    (row_square B A a b c (x+z) S).restrict (Set.Subset.refl S) hz⟩

theorem row_support (hb : B.Complete) (hs : S ⊆ allPairs A) (hc : (ambient B).Closed S)
    (hz : ∀ t ∈ S, detSum A a b c t = 0) :
    let C := rowChain B A a b c (x+z)
    let M := support W A a b c S
    (C.cycles S).Supported (C.boundaries S (period (x+z))) M ∧
    (C.flip.cycles S).Supported (C.flip.boundaries S 0) M := by
  have hD := h.row_data hb
  have he : RowData (ambient B) (W ∘ ground) (A ∘ ground) firstVec secondVec S
      (rootDegrees u v w) (colDegrees (x+z)) (period (x+z)) :=
    { hD with lmem := fun y hy => hD.lmem y (hs hy), rmem := fun y hy => hD.rmem y (hs hy) }
  exact he.supported (offset ι) hc (a := a) (b := b) (c := c) hz

variable [Finite σ] [IsAlgClosed F]

set_option maxHeartbeats 60000 in
theorem row_index (hb : B.Complete) (a b c : Factors F) (S : Set (Site X (Maps F))) :
    chainIndex (x+z) (rowChain B A a b c (x+z)) S =
    twist (rows (u,0) (v,0) (w,0) (0,1))
      (alignedIndex (x+z) ((regular (ambient B)).trim S)) := by
  let C := singleRow (ambient B) (A ∘ ground) firstVec secondVec a b c (colDegrees (x+z)) (offset ι)
  have hn (i : Labels) : (C i).Nice :=
    diagram_nice h.row_factors _ _ _
  have hp (i : Labels) : LineFactors (C i).P (fun j => colDegrees (x+z) j + offset ι) :=
    diagonal_factors _ _
  have hq (i : Labels) : LineFactors (C i).Q
      (fun j => pairDegree (rootDegrees u v w) j + offset ι) := h.row_factors.shift _
  have hh := nineteen_index (C := C) hn hb hp hq (x+z) S
  rw [row_character h.weight] at hh
  exact hh

set_option maxHeartbeats 60000 in
theorem row_residue (hb : B.Complete) (a b c : Factors F) :
    (eulerEdges (x+z) (rowChain B A a b c (x+z))
      (domain (radicals W A) (allMaps (Vec 8 F) A))).residue =
    twist (rows (u,0) (v,0) (w,0) (0,1)) (freeTerm B W A (x+z)) := by
  have he := chain_residue (h.row_nice a b c (x+z)) hb (x+z)
    (domain (radicals W A) (allMaps (Vec 8 F) A))
  exact he.trans (h.row_index hb a b c _)

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
