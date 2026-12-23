module

public import OctonionRank.RankTwenty.TwoProduct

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

abbrev Cols (F : Type*) [Field F] := Three → Vec 3 F

variable {s : Cols F} {j : Three} {z : Vec 3 F}


def expandCols (s : Cols F) : Module.End F (Vec 3 F) :=
  ∑ i : Three, (LinearMap.proj i).smulRight (s i)

theorem expand_sum (s : Cols F) (u : Vec 3 F) : expandCols s u = ∑ i, u i • s i := by
  simp [expandCols,LinearMap.sum_apply]

theorem expand_apply (s : Cols F) (u : Vec 3 F) (i : Three) : expandCols s u i =
    u 0 * s 0 i + u 1 * s 1 i + u 2 * s 2 i := by
  simp [expand_sum,Fin.sum_univ_succ,add_assoc]

def cof (s : Cols F) : Module.End F (Vec 3 F) where
  toFun u i := bracket u (s (i+1)) (s (i+2))
  map_add' u v := by
    funext i; simp only [bracket_def,Pi.add_apply]; ring
  map_smul' r u := by
    funext i; simp only [bracket_def,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem cof_apply (s : Cols F) (u : Vec 3 F) (i : Three) :
    cof s u i = bracket u (s (i+1)) (s (i+2)) := rfl

def detCols (s : Cols F) := bracket (s 0) (s 1) (s 2)

theorem cof_expand (s : Cols F) (u : Vec 3 F) :
    cof s (expandCols s u) = detCols s • u := by
  funext i
  fin_cases i <;> norm_num [detCols,cof_apply,bracket_def,expand_apply,Three] <;> ring

theorem expand_cof (s : Cols F) (u : Vec 3 F) :
    expandCols s (cof s u) = detCols s • u := by
  funext i
  fin_cases i <;> norm_num [detCols,cof_apply,bracket_def,expand_apply,Three] <;> ring

end Triality

end
end OctonionRank.RankTwenty.Hilbert
