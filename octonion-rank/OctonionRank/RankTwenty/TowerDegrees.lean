module

public import OctonionRank.RankTwenty.RowControl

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


abbrev G := Degrees (More I₄)
abbrev T := D × ℤ

def four (r s t l : Γ) : D →+ Γ where
  toFun a := a (.inl (.inl (.inr ()))) • r + a (.inl (.inl (.inl ()))) • s +
    a (.inl (.inr ())) • t + a (.inr ()) • (t+l)
  map_zero' := by simp
  map_add' := by
    intro a b
    simp only [Pi.add_apply,add_smul]
    abel

theorem four_x (r s t l : Γ) : four r s t l x = r := by
  simp [x,topDeg,x₂,four,base_apply,fiberDeg,enlarge_apply]

theorem four_z (r s t l : Γ) : four r s t l z = s := by
  simp [z,topDeg,z₂,four,base_apply,axis]

theorem four_u (r s t l : Γ) : four r s t l u = t := by
  simp [u,u₃,four,base_apply,fiberDeg,enlarge_apply]

theorem four_v (r s t l : Γ) : four r s t l v = l := by
  rw [v,map_sub,four_u]
  simp [four,fiberDeg,enlarge_apply,add_sub_cancel_left]

theorem four_id (a : D) : four x z u v a = a := by
  simp only [four,AddMonoidHom.coe_mk,ZeroHom.coe_mk,plane_degree]
  funext i
  rcases i with (((i|i)|i)|i) <;> cases i <;>
    simp [x,topDeg,x₂,z,z₂,u,u₃,base_apply,fiberDeg,enlarge_apply,axis]

theorem four_ext {r s : D →+ Γ} (hx : r x = s x) (hz : r z = s z)
    (hu : r u = s u) (hv : r v = s v) : r = s := by
  apply DFunLike.ext
  intro a
  rw [← four_id a]
  simp only [four,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,map_zsmul,hx,hz,hu,hv]

abbrev baseLine : D →+ G := baseDeg I₄
abbrev fiber : G := fiberDeg I₄

def five (r s t l d : Γ) : G →+ Γ :=
  ((four r s t l).coprod (zmultiplesHom Γ d)).comp (enlarge I₄).symm.toAddMonoidHom

theorem five_base (r s t l d : Γ) (g : D) :
    five r s t l d (baseLine g) = four r s t l g := by
  change four r s t l ((enlarge I₄).symm (enlarge I₄ (g,0))).1 +
    zmultiplesHom Γ d ((enlarge I₄).symm (enlarge I₄ (g,0))).2 = _
  simp

theorem five_fiber (r s t l d : Γ) : five r s t l d fiber = d := by
  change four r s t l ((enlarge I₄).symm (enlarge I₄ (0,1))).1 +
    zmultiplesHom Γ d ((enlarge I₄).symm (enlarge I₄ (0,1))).2 = _
  simp

theorem five_ext {r s : G →+ Γ} (hx : r (baseLine x) = s (baseLine x))
    (hz : r (baseLine z) = s (baseLine z)) (hu : r (baseLine u) = s (baseLine u))
    (hv : r (baseLine v) = s (baseLine v)) (hf : r fiber = s fiber) : r = s := by
  have he := four_ext (r := r.comp baseLine) (s := s.comp baseLine) hx hz hu hv
  apply DFunLike.ext
  intro g
  obtain ⟨⟨a,n⟩,rfl⟩ := (enlarge I₄).surjective g
  rw [grow_deg,map_add,map_add,map_zsmul,map_zsmul]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun he a) (congrArg (n • ·) hf)

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
