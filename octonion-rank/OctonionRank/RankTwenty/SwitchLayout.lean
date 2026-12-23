module

public import OctonionRank.RankTwenty.FiberModel

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone Board
namespace Tower

open CyclicTest
variable {a b c : Factors F}
variable {t s r : Node F}

set_option maxHeartbeats 50000

abbrev hidden {I : Type*} (f : I → Node F) :=
  verticalSpace (E := Maps F) f (allMaps (Vec 8 F) frame)
abbrev Slice {I : Type*} (f : I → Node F) := Total (F := F) (E := Maps F) (hidden f)
abbrev src (F : Type*) [Field F] := Slice (sourceMap F)
abbrev dst (a b c : Factors F) := Slice (targetMap a b c)
abbrev placeSrc (F : Type*) [Field F] := layout (F := F) (X := Flag F) (E := Maps F) (sourceMap F) (hidden (sourceMap F))
abbrev placeDst (a b c : Factors F) := reversed (F := F) (X := Flag F) (E := Maps F) (targetMap a b c) (hidden (targetMap a b c))
abbrev boardSrc (F : Type*) [Field F] := (BaseBoard F).along (placeSrc F)
abbrev boardDst (a b c : Factors F) := (BaseBoard F).along (placeDst a b c)

def levelSrc (d : ℤ) (g : G) := enlarge _ (g-rawShift d,d-19)
def levelDst (d : ℤ) (g : G) := reflectDegree I₄ (enlarge _ (g,d))

theorem src_region (F : Type*) [Field F] : Region (BaseBoard F) (front F) (placeSrc F) := by
  have h := region_layout (E := Maps F) (source_region F) (allMaps (Vec 8 F) frame)
  exact h

theorem dst_region (hl : Law a b c) : Region (BaseBoard F) (rear a b c) (placeDst a b c) := by
  have h := region_reversed (E := Maps F) (target_region hl) (allMaps (Vec 8 F) frame)
  exact h

variable {P R : System (BaseBoard F) E}

theorem plus_rep (hp : P.Confined (front F)) (d : ℤ) :
    Represents (E := Maps F) (V := E) (W := hidden (sourceMap F)) (plusPart P d) (P.induce (placeSrc F)) (levelSrc d) := by
  unfold plusPart
  rw [System.induce_shift]
  intro i g u
  rw [System.shift_apply]
  have h := level_layout (E := Maps F) (V := E) (P := P) (U := radicals W frame) (W := allMaps (Vec 8 F) frame)
    (e := sourceMap F) (n := d-19) (d := g-rawShift d) (i := i) (u := u) hp
  exact h

theorem minus_rep (hr : R.Confined (rear a b c)) (d : ℤ) :
    Represents (E := Maps F) (V := E) (W := hidden (targetMap a b c)) (minusPart a b c R d) (R.induce (placeDst a b c)) (levelDst d) := by
  intro i g u
  exact level_reversed (E := Maps F) (V := E) (P := R) (U := rightRad frame a b c) (W := allMaps (Vec 8 F) frame)
    (e := targetMap a b c) (n := d) (d := g) (i := i) (u := u) hr

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
