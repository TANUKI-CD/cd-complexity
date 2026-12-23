module

public import OctonionRank.RankTwenty.ExchangeBridge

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


def leftSide (W : X → Space F) (A : X → Three → Vec 8 F) :=
  domain (radicals W A) (allMaps (Vec 8 F) A)

def rightSide (A : X → Three → Vec 8 F) (a b c : Factors F) :=
  domain (allMaps (Vec 8 F) A) (rightRad A a b c)

def transferShift (x z : Γ) := 6 • x + 9 • z

def transposed (g : Γ) (P : Edge Γ × Edge Γ) :=
  (Edge.shift P.2 g 8 (-7),Edge.shift P.1 g 7 (-8))

theorem left_sub (W : X → Space F) (A : X → Three → Vec 8 F) : leftSide W A ⊆ allPairs A :=
  fun _ h => ⟨(mem_radicalB.mp h.1).1,h.2⟩

theorem right_mem {t : Site X (Maps F)} (h : t ∈ rightSide A a b c) :
    t.2 ∈ allMaps (Vec 8 F) A t.1.1 ∧
      ∀ v ∈ allMaps (Vec 8 F) A t.1.1, kappa (A t.1.1) a b c v t.2 = 0 :=
  (mem_perpendicular (E := Maps F) (V := Maps F)).mp h.2

theorem right_sub (A : X → Three → Vec 8 F) (a b c : Factors F) :
    rightSide A a b c ⊆ allPairs A :=
  fun _ h => ⟨h.1,(right_mem h).1⟩

theorem right_zero (A : X → Three → Vec 8 F) (a b c : Factors F) :
    ∀ t ∈ rightSide A a b c, detSum A a b c t = 0 :=
  fun _ h => (right_mem h).2 _ h.1

namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

theorem left_zero (hl : Law a b c) : ∀ t ∈ leftSide W A, detSum A a b c t = 0 := by
  intro t ht
  exact ((kappa_radical hl (h.basis _) (h.flag _).dim).mp ht.1).2 _ ht.2

variable [Finite ι] [DecidableEq ι]

theorem left_closed (hb : B.Complete) (h₂ : (2:F) ≠ 0) : (ambient B).Closed (leftSide W A) := by
  have ht := domain_closed (E := Maps F) (mapBasis F)
    (h.radical_family hb h₂).bundled (h.maps_family hb).bundled
  exact ht

theorem right_closed (hb : B.Complete) (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    (ambient B).Closed (rightSide A a b c) := by
  have ht := domain_closed (E := Maps F) (mapBasis F)
    (h.maps_family hb).bundled (h.right_family hb h₂ hl).bundled
  exact ht

variable [Finite σ] [IsAlgClosed F]

set_option maxHeartbeats 60000 in
theorem interchange (hb : B.Complete) (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    edgePair (x+z) (rowChain B A a b c (x+z)) (leftSide W A) =
      transposed (transferShift x z) (edgePair (x+z) (rowChain B A a b c (x+z)) (rightSide A a b c)) := by
  obtain ⟨l,he,ht⟩ := h.bridge hb h₂ hl
  have hh := bridge_edges (h.row_nice a b c (x+z)) hb ht
    (h.row_homog hb a b c (Set.Subset.refl (allPairs A))) (row_square B A a b c (x+z) (allPairs A))
  rw [swaps_fifteen _ _ _ (normal_length he),he.sum h.weight,
    show -(9 • x + 6 • z) + 15 • (x+z) = transferShift x z by unfold transferShift; abel] at hh
  exact hh

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
