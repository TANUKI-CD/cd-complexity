module

public import OctonionRank.RankTwenty.TowerTranslation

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


theorem Corresponds.cut {R P : Edge D} (h : Corresponds R P)
    (l m r s : ℤ) (hr : r-s=15) :
    subst (Edge.reverse D)
       (Edge.cut (Edge.shift R (transferShift x z) r s).2 (l+(r+19)) (m+(r+19))) =
    CyclicTest.turn rotateIndex translation (Edge.cut P.1 l m) := by
  apply index_ext
  rintro ⟨g,n⟩
  rw [value_subst,CyclicTest.turn,value_subst,value_shift,cut_value]
  change value (Edge.cut _ _ _) (g,-n) = _
  rw [Edge.cut,← Finset.sum_Ico_add',value,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change value (twist _ (twist _ (R.2 _))) (g,-n) = _
  rw [value_shift,value_shift,Prod.mk_sub_mk,Prod.mk_sub_mk,sub_zero,
    show i+(r+19)-r=i+19 by omega,show -n- -(i+(r+19))-s= -n+i+34 by omega]
  exact h g n i

def Related (R P : Edge D × Edge D) :=
  Corresponds R.1 P.1 ∧ Corresponds R.2 P.2

theorem Related.negative {R P : Edge D × Edge D} (h : Related R P) (l m : ℤ) :
    Edge.negative (transposed (transferShift x z) R) l m =
      -CyclicTest.turn rotateIndex translation (Edge.positive P l m) := by
  have he := h.2.cut l m 8 (-7) (by decide)
  have ho := h.1.cut l m 7 (-8) (by decide)
  norm_num at he ho
  rw [Edge.negative,transposed]
  dsimp only
  rw [he,ho,← neg_sub]
  rfl

def forward (a b c : Factors F) :=
  edgePair (x+z) (rowChain (flags F) frame a b c (x+z)) (leftSide W frame)

def backward (a b c : Factors F) :=
  edgePair (x+z) (rowChain (flags F) frame a b c (x+z)) (rightSide frame a b c)

variable {a b c : Factors F} [IsAlgClosed F]

theorem valid (h₂ : (2:F) ≠ 0) (hl : Law a b c) (hm : Floor a b c 10) :
    Edge.Ready (forward a b c) x z u v w :=
  (oriented F).ready (flag_closed h₂) h₂ generates hl hm

theorem comparison (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    forward a b c = transposed (transferShift x z) (backward a b c) :=
  (oriented F).interchange (flag_closed h₂) h₂ hl

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
