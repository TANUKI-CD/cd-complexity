module

public import OctonionRank.RankTwenty.RowContract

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


def Short (s : Cols F) := ∀ (j : Three) (z : Vec 3 F), detCols (replace s j z) = 0

theorem replace_eq (s : Cols F) (j : Three) (z : Vec 3 F) :
    detCols (replace s j z) = bracket (s (j+1)) (s (j+2)) z := by
  fin_cases j <;> norm_num [detCols,replace,bracket_def,Three] <;> ring

theorem minor_zero (h : ∀ z, bracket u v z = 0) (i j : Three) : u i * v j = u j * v i := by
  have ha := h ![1,0,0]
  have hb := h ![0,1,0]
  have hc := h ![0,0,1]
  simp [bracket_def,sub_eq_zero] at ha hb hc
  fin_cases i <;> fin_cases j <;> first | rfl | exact ha | exact hb | exact hc | exact ha.symm | exact hb.symm | exact hc.symm

theorem Short.minor (h : Short s) (k i j : Three) :
    s (k+1) i * s (k+2) j = s (k+1) j * s (k+2) i :=
  minor_zero (fun z => (replace_eq s k z).symm.trans (h k z)) i j

theorem Short.forms (h : Short s) (ha : BasisOn W A) (hd : finrank F W = 3)
    (k : Three) (hl : s (k+1) = l ∘ A) (hm : s (k+2) = m ∘ A)
    {x y : Vec 8 F} (hx : x ∈ W) (hy : y ∈ W) : l x * m y = l y * m x := by
  have he := h.minor k
  rw [hl,hm] at he
  exact ha.symmetric (R := l.smulRight m) hd he x hx y hy

theorem short_triple (ha : BasisOn W A) (hd : finrank F W = 3)
    (h : ∀ i, Short ![a i ∘ A,(b i).comp L ∘ A,(c i).comp M ∘ A]) :
    Full W L M a b c := by
  exact ⟨fun i _ _ hx hy => (h i).forms (l := a i) (m := (b i).comp L) ha hd 2 rfl rfl hx hy,
    fun i _ _ hx hy => (h i).forms (l := (b i).comp L) (m := (c i).comp M) ha hd 0 rfl rfl hx hy,
    fun i _ _ hx hy => (h i).forms (l := (c i).comp M) (m := a i) ha hd 1 rfl rfl hx hy⟩

end Triality

end
end OctonionRank.RankTwenty.Hilbert
