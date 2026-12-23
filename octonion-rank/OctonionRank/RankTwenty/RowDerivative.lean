module

public import OctonionRank.RankTwenty.RowMatrix

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System Matrix
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {o : X} {g h d : Γ}
  {A D : Three → Vec 8 F} {W : Space F} {L M : Map8 F} {H : Pack F E}
  {p q r : Row F} {l m n : Form F} {u v w : Vec 3 F} {a b c : Factors F} {T S : Maps F}
variable {s : Cols F} {j : Three} {z : Vec 3 F}


def replace (s : Cols F) (j : Three) (z : Vec 3 F) : Cols F :=
  fun i => if i=j then z else s i

def partialUp (j : Three) (z : Vec 3 F) : Module.End F (Vec 3 F) :=
  (LinearMap.proj j).smulRight z

def partialDown (s : Cols F) (j : Three) (z : Vec 3 F) : Module.End F (Vec 3 F) :=
  LinearMap.pi fun i => if i=j then 0 else (LinearMap.proj i).comp (cof (replace s j z))

theorem partialUp_apply (j : Three) (z u : Vec 3 F) : partialUp j z u = u j • z := rfl

theorem partialDown_apply (s : Cols F) (j : Three) (z u : Vec 3 F) (i : Three) :
    partialDown s j z u i = if i=j then 0 else cof (replace s j z) u i := by
  by_cases he : i = j <;> simp [partialDown,he]

set_option maxHeartbeats 900000 in
theorem adj_partial (s : Cols F) (j : Three) (z u : Vec 3 F) :
    cof s (partialUp j z u) + partialDown s j z (expandCols s u) =
      detCols (replace s j z) • u := by
  funext i
  fin_cases j <;> fin_cases i <;>
    norm_num [partialDown_apply,partialUp_apply,cof_apply,expand_apply,detCols,replace,
      bracket_def,Three] <;> ring

set_option maxHeartbeats 900000 in
theorem partial_adj (s : Cols F) (j : Three) (z u : Vec 3 F) :
    expandCols s (partialDown s j z u) + partialUp j z (cof s u) =
      detCols (replace s j z) • u := by
  funext i
  fin_cases j <;> fin_cases i <;>
    norm_num [partialDown_apply,partialUp_apply,cof_apply,expand_apply,detCols,replace,
      bracket_def,Three] <;> ring

end Triality

end
end OctonionRank.RankTwenty.Hilbert
