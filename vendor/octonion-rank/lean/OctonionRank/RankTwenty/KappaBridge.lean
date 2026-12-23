module

public import OctonionRank.RankTwenty.OrthBridge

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

variable {a b c : Factors F}

def determinantSum (A : X → Three → Vec 8 F) (a b c : Factors F) :=
  fun t => kappa (A t) a b c

def rightRad (A : X → Three → Vec 8 F) (a b c : Factors F) :=
  orth (E := Maps F) (V := Maps F) (determinantSum A a b c)
    (allMaps (Vec 8 F) A) (allMaps (Vec 8 F) A)

namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

theorem left_kernel (hl : Law a b c) (t : X) :
    perpendicular (E := Maps F) (V := Maps F) (kappa (A t) a b c).flip
      (allMaps (Vec 8 F) A t) (allMaps (Vec 8 F) A t) = radicals W A t := by
  ext T
  rw [mem_perpendicular]
  exact (kappa_radical hl (h.basis t) (h.flag t).dim).symm

theorem pair_regular (a b c : Factors F) :
    PairRegular (E := Maps F) (V := Maps F) B (determinantSum A a b c)
      (allMaps (Vec 8 F) A) (allMaps (Vec 8 F) A) (x+z) := by
  rw [← h.total_eq]
  exact kappa_regular h.adapted a b c

variable [Finite ι] [DecidableEq ι]

theorem bridge (hb : B.Complete) (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    ∃ l, NormalList x z u v w l ∧
      Bridge (E := Maps F) (V := Maps F) B (determinantSum A a b c) (x+z)
        (radicals W A) (allMaps (Vec 8 F) A) (allMaps (Vec 8 F) A) (rightRad A a b c) l := by
  obtain ⟨l,he,hc,_⟩ := h.cut hb h₂
  have hu := (h.maps_family hb).bundled
  exact ⟨_,he,Bridge.of_exact hc hu hu (h.pair_regular a b c) (h.left_kernel hl)⟩

theorem right_family (hb : B.Complete) (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    Family (E := Maps F) B (rightRad A a b c) 9 := by
  obtain ⟨_,_,he⟩ := h.bridge hb h₂ hl
  refine ⟨fun t => ?_,he.ends.2.1.gen⟩
  have hh := perpendicular_dim (E := Maps F) (V := Maps F) (kappa (A t) a b c)
    (allMaps (Vec 8 F) A t) (allMaps (Vec 8 F) A t)
  rw [h.left_kernel hl,(h.radical_family hb h₂).dim] at hh
  exact Nat.add_right_cancel hh

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
