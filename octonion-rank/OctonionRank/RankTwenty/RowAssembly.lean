module

public import OctonionRank.RankTwenty.RowFamily

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {S : Set X} {o : X}
  {g h k r e : Γ} {d : Three → Γ} {j : Three}
  {P Q : System B (Vec 3 F)} {s : X → Cols F} {u v w z : X → Vec 3 F}

variable {A : X → Three → Vec 8 F} {Y : X → Space F} {m : Three → Γ}
  {T : X → Maps F}

variable {U : X → Maps F} {a b c : Factors F}

open TwoStep


def columnsAt (A : Three → Vec 8 F) (T U : Maps F) (a b c : Factors F) (i : Labels) : Cols F :=
  ![values A (pack A (a i)),values A (pushPack (b i) T),values A (pushPack (c i) U)]

def matrices (A : X → Three → Vec 8 F) (T U : X → Maps F) (a b c : Factors F)
    (i : Labels) (y : X) : Cols F := columnsAt (A y) (T y) (U y) a b c i

def singleRow (B : Cone F Γ X σ) (A : X → Three → Vec 8 F) (T U : X → Maps F) (a b c : Factors F)
    (d : Three → Γ) (r : Γ) (i : Labels) :=
  diagram (rowSystem B A) d r (matrices A T U a b c i)

def complex (B : Cone F Γ X σ) (A : X → Three → Vec 8 F) (T U : X → Maps F)
    (a b c : Factors F) (d : Three → Γ) (r k : Γ) :=
  nineteen (singleRow B A T U a b c d r) k

structure RowData (B : Cone F Γ X σ) (Y : X → Space F) (A : X → Three → Vec 8 F)
    (T U : X → Maps F) (S : Set X) (m d : Three → Γ) (k : Γ) : Prop where
  adapted : ∀ y, Adapted B y Y A m
  bundled : Bundled B (allMaps (Vec 8 F) A)
  weights : d 0 = total m
  period : total d-(total m+total m) = k
  left : ∀ y, RegV B y (d 1) T
  right : ∀ y, RegV B y (d 2) U
  lmem : ∀ y ∈ S, T y ∈ allMaps (Vec 8 F) A y
  rmem : ∀ y ∈ S, U y ∈ allMaps (Vec 8 F) A y

theorem complex_square (B : Cone F Γ X σ) (A : X → Three → Vec 8 F) (T U : X → Maps F)
    (a b c : Factors F) (d : Three → Γ) (r k : Γ) (S : Set X) :
    (complex B A T U a b c d r k).Square S (fun y => kappa (A y) a b c (T y) (U y)) := by
  have hh := nineteen_square (C := singleRow B A T U a b c d r)
    (f := fun i y => detCols (matrices A T U a b c i y))
    (fun i => diagram_square _ _ _ _ S) k
  refine hh.restrict (Set.Subset.refl _) ?_
  intro y _
  rw [Finset.sum_apply,kappa_apply]
  rfl

theorem complex_nice [Finite σ] (hf : LineFactors (rowSystem B A) (pairDegree m))
    (T U : X → Maps F) (a b c : Factors F) (d : Three → Γ) (r k : Γ) :
    (complex B A T U a b c d r k).Nice :=
  nineteen_nice (fun i => diagram_nice hf d r (matrices A T U a b c i)) k

namespace RowData
variable (hD : RowData B Y A T U S m d k)
include hD

theorem cols (a b c : Factors F) (i : Labels) (y : X) :
    OnCols (rowSystem B A) S y d (matrices A T U a b c i) := by
  intro j
  fin_cases j
  · change (rowSystem B A).OnSet S y (d 0) _
    rw [hD.weights]
    exact OnSet.of_mem ((hD.adapted y).pack_row (a i))
  · exact on_pushed hD.bundled (hD.left y) hD.lmem (b i)
  exact on_pushed hD.bundled (hD.right y) hD.rmem (c i)

theorem homog (a b c : Factors F) (r : Γ) (y : X) :
    (complex B A T U a b c d r k).Homog S y 0 k := by
  apply nineteen_homog
  intro i
  have hh := (hD.cols a b c i y).diagram (hD.adapted y).detGrade r
  rw [hD.period] at hh
  exact hh

end RowData

end Triality

end
end OctonionRank.RankTwenty.Hilbert
