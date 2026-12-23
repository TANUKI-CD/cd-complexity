module

public import OctonionRank.RankTwenty.VectorProject

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {p : X → X} {l : X → F}

def DivDiff (B : Cone F Γ X σ) (x : X) (p : X → X) (h : Γ) (l : X → F) (g : Γ) (f : X → F) :=
  ∃ q, Reg B x (g-h) q ∧ ∀ y, f y - f (p y) = l y * q y

structure Variation (B : Cone F Γ X σ) (x : X) (p : X → X) (h : Γ) (l : X → F) : Prop where
  fix : p x = x
  reg : Reg B x h l
  step : ∀ j, DivDiff B x p h l (B.deg j) (B.coord j)

namespace Variation
variable (k : Variation B x p h l)
include k

theorem regular : B.RegularAt B p (AddMonoidHom.id _) x := by
  intro j
  obtain ⟨q,hq,he⟩ := k.step j
  have hr := k.reg.mul hq
  rw [add_sub_cancel] at hr
  exact ((reg_coord B x j).sub hr).congr (Eventually.of_forall fun y =>
    (show B.coord j y - l y * q y = B.coord j (p y) by rw [← he,sub_sub_cancel]))

theorem form (hf : f ∈ B.forms g) : DivDiff B x p h l g f := by
  refine (generated_induction (P := fun g f => f ∈ B.forms g ∧ DivDiff B x p h l g f)
    hf ?_ ?_ ?_ ?_ ?_).2
  · intro _ _ ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp ht)
    exact ⟨B.one,0,reg_zero,by simp⟩
  · exact fun _ => ⟨Submodule.zero_mem _,0,reg_zero,by simp⟩
  · rintro _ f u ⟨hf,a,ha,he⟩ ⟨hu,b,hb,hd⟩
    refine ⟨Submodule.add_mem _ hf hu,_,ha.add hb,fun y => ?_⟩
    simp only [Pi.add_apply]
    linear_combination he y + hd y
  · rintro _ r f ⟨hf,a,ha,he⟩
    refine ⟨Submodule.smul_mem _ _ hf,_,ha.scale r,fun y => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination r * he y
  rintro j g f ⟨hf,a,ha,he⟩
  obtain ⟨b,hb,hd⟩ := k.step j
  have hr : Reg B x g f := by
    exact reg_form (by assumption)
  have h₁ := (reg_coord B x j).mul ha
  have h₂ := (k.regular.reg (by rw [k.fix]; exact hr)).mul hb
  rw [show B.deg j+(g-h)=g+B.deg j-h by abel] at h₁
  rw [AddMonoidHom.id_apply,← add_sub_assoc] at h₂
  refine ⟨B.forms_fg.stable j _ _ hf,_,h₁.add h₂,fun y => ?_⟩
  simp only [Cone.op,smul_eq_mul,Pi.mul_apply,Pi.add_apply,Function.comp_apply]
  linear_combination B.coord j y * he y + f (p y) * hd y

theorem difference (hf : Reg B x g f) :
    ∃ q, Reg B x (g-h) q ∧ ∀ᶠ y in B.near x, f y - f (p y) = l y * q y := by
  obtain ⟨r,a,ha,hx,he⟩ := hf
  obtain ⟨b,hb,hd⟩ := k.form he
  obtain ⟨c,hc,ht⟩ := k.form ha
  have hu := (show Reg B x g f from ⟨_,_,ha,hx,he⟩).mul hc
  rw [← add_sub_assoc] at hu
  have hv := (hb.sub hu).div (k.regular.form ha) (by simp [k.fix,hx])
  rw [AddMonoidHom.id_apply,show g+r-h-r=g-h by abel] at hv
  refine ⟨_,hv,?_⟩
  filter_upwards [(k.regular.form ha).nonzero (by simp [k.fix,hx])] with y hy
  have h' := hd y
  simp only [smul_eq_mul,Pi.mul_apply] at h'
  simp only [Pi.div_apply,Pi.sub_apply,Pi.mul_apply,Function.comp_apply,← mul_div_assoc]
  apply (eq_div_iff (show a (p y) ≠ 0 from hy)).mpr
  linear_combination h' - f y * ht y

end Variation

end
end OctonionRank.RankTwenty.Hilbert
