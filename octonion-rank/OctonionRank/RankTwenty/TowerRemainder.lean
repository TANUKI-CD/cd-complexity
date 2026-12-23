module

public import OctonionRank.RankTwenty.TowerConclusion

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


abbrev BaseBoard (F : Type*) [Field F] := ambient (flags F)
abbrev Big (F : Type*) [Field F] := TwoStep.roof F

def Compared (R S P Q : System (BaseBoard F) E) :=
  ∀ b : ℤ, ((mirror R).fixed b).live.delta ((mirror S).fixed b).live =
    subst rotation.toAddMonoidHom (twist (t (rawShift b))
      ((P.fixed (b-19)).live.delta (Q.fixed (b-19)).live))

theorem Compared.corresponds {R S P Q : System (BaseBoard F) E}
    (h : Compared R S P Q) :
    Corresponds (edges (x+z) R - edges (x+z) S) (edges (x+z) P - edges (x+z) Q) := by
  intro g n i
  rw [delta_second,h,add_sub_cancel_right,delta_first,
    value_shift,value_subst,value_subst,value_shift,value_subst,Prod.mk_sub_mk,sub_zero]
  exact congrArg (value _) (rot_grade g n i)

def diagram19 (a b c : Factors F) := rowChain (flags F) frame a b c (x+z)

def ComparisonGoal (a b c : Factors F) :=
  let R := diagram19 a b c
  let P := diagram19 c a b
  let S := rightSide frame a b c
  let D := leftSide (W (F := F)) frame
  let k := period (x+z)
  Compared (R.cycles S) (R.boundaries S k) (P.cycles D) (P.boundaries D k) ∧
  Compared (R.flip.cycles S) (R.flip.boundaries S 0) (P.flip.cycles D) (P.flip.boundaries D 0)

theorem ComparisonGoal.related {a b c : Factors F} (h : ComparisonGoal a b c) :
    Related (backward a b c) (forward c a b) := ⟨h.1.corresponds,h.2.corresponds⟩

theorem exclude_of_comparison [IsAlgClosed F] (h₂ : (2:F) ≠ 0)
    (h : ∀ a b c : Factors F, Law a b c → Floor a b c 10 → ComparisonGoal a b c)
    {a b c : Factors F} (hl : Law a b c) (hm : Floor a b c 10) : False :=
  contradiction_of_related h₂ hl hm (h a b c hl hm).related (h b c a hl.rot hm.rot).related
    (h c a b hl.rot.rot hm.rot.rot).related

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
