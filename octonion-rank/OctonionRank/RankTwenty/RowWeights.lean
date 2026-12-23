module

public import OctonionRank.RankTwenty.RowSupport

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


def rootDegrees (u v w : Degrees ι) := triple (place u 0 0) (place v 0 0) (place w 0 0)

def colDegrees (d : Degrees ι) := triple (place d 0 0) (place (0 : Degrees ι) 1 0) (place 0 0 1)

def offset (ι : Type*) : Grid ι := place 0 0 (-1)

theorem root_total (u v w : Degrees ι) : total (rootDegrees u v w) = place (u+v+w) 0 0 := by
  change place u 0 0 + place v 0 0 + place w 0 0 = _
  rw [place_add,place_add,zero_add,zero_add]

theorem col_total (d : Degrees ι) : total (colDegrees d) = place d 1 1 := by
  change place d 0 0 + place 0 1 0 + place 0 0 1 = _
  simp [place_add]

theorem col_period (hd : u+v+w = d) :
    total (colDegrees d) - (total (rootDegrees u v w) + total (rootDegrees u v w)) =
      period d := by
  simp [col_total,root_total,hd,place_add,place_sub,period]

theorem even_sum (d : Degrees ι) :
    (∑ j, t (weight d (colDegrees d j + offset ι))) =
      t (d,1) + t (d,2) + 1 := by
  rw [Fin.sum_univ_three]
  simp [colDegrees,triple,offset,place_add,weight_place]
  exact t_zero

theorem odd_sum (d u v w : Degrees ι) :
    (∑ j, t (weight d (pairDegree (rootDegrees u v w) j + offset ι))) =
      (t (u+v,0) + t (u+w,0) + t (v+w,0)) * t ((0,1) : Degrees ι × ℤ) := by
  have hs := pair_add (u,(0:ℤ)) (v,0) (w,0)
  simp only [Prod.mk_add_mk,add_zero] at hs
  rw [← hs,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← t_add]
  have hh (i : Three) : rootDegrees u v w i = place (triple u v w i) 0 0 := by
    fin_cases i <;> rfl
  have he (i : Three) : triple (u,0) (v,0) (w,0) i = (triple u v w i,(0:ℤ)) := by
    fin_cases i <;> rfl
  simp [pairDegree,hh,he,place_add,offset,weight_place,Prod.mk_add_mk]

theorem row_character (hd : u+v+w = d) :
    character d (fun j => colDegrees d j + offset ι)
      (fun j => pairDegree (rootDegrees u v w) j + offset ι) =
    rowTerm (line (u,0)) (line (v,0)) (line (w,0)) (line (0,1)) := by
  rw [character,even_sum,odd_sum]
  simp only [rowTerm,Units.val_mul,line_val,add_mul,← t_add,Prod.mk_add_mk,hd,add_zero,zero_add]
  norm_num
  ring

end Triality

end
end OctonionRank.RankTwenty.Hilbert
