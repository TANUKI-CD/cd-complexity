module

public import OctonionRank.RankTwenty.QuadProjection

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Cone
namespace Quad

variable {n : ℤ} {f k : Quadric F → F}

def Split (n : ℤ) (f : Quadric F → F) := ∃ g ∈ powers F (Vec 7 F) n,
  ∃ h ∈ powers F (Vec 7 F) (n-1), ∀ y, f y = g (down y) + h (down y) * level y

theorem split_coord (h₂ : (2:F) ≠ 0) (i : Fin 8) :
    Split 1 ((quadric F).coord i) := by
  have h : ∃ (l : Module.Dual F (Vec 7 F)) (r : F), ∀ u s, pack u s i = l u + r * s := by
    fin_cases i
    · exact ⟨LinearMap.proj 0,1,fun u s => by simp [pack,add_comm]⟩
    · exact ⟨LinearMap.proj 1,0,fun u s => by simp [pack]⟩
    · exact ⟨LinearMap.proj 2,0,fun u s => by simp [pack]⟩
    · exact ⟨LinearMap.proj 3,0,fun u s => by simp [pack]⟩
    · exact ⟨LinearMap.proj 4,0,fun u s => by simp [pack]⟩
    · exact ⟨LinearMap.proj 5,0,fun u s => by simp [pack]⟩
    · exact ⟨LinearMap.proj 6,0,fun u s => by simp [pack]⟩
    exact ⟨-LinearMap.proj 0,1,fun u s => by simp [pack]; ring⟩
  obtain ⟨l,r,he⟩ := h
  refine ⟨_,powers_linear l,_,powers_const r,fun y => ?_⟩
  change tip y i = _
  rw [← pack_down h₂,he]

theorem Split.prod (h₂ : (2:F) ≠ 0) (hf : Split n f) (hk : Split 1 k) :
    Split (n+1) (f*k) := by
  obtain ⟨a,ha,b,hb,h⟩ := hf
  obtain ⟨c,hc,d,hd,h'⟩ := hk
  have hm := powers_mul (powers_mul hb hd) (branch_form F)
  have hn := powers_mul hb hc
  have ho := powers_mul ha hd
  rw [show n-1+(1-1)+2=n+1 by omega] at hm
  rw [sub_add_cancel] at hn
  rw [sub_self,add_zero] at ho
  have hr := Submodule.add_mem _ ho hn
  rw [← add_sub_cancel_right n 1] at hr
  refine ⟨_,Submodule.add_mem _ (powers_mul ha hc) hm,_,hr,fun y => ?_⟩
  simp only [Pi.mul_apply,h,h',Pi.add_apply,← level_sq h₂]
  ring

theorem split_forms (h₂ : (2:F) ≠ 0) {g : Degrees Unit}
    (hf : f ∈ (quadric F).forms g) : Split (g ()) f := by
  refine generated_induction (P := fun g f => Split (g ()) f) hf ?_ ?_ ?_ ?_ ?_
  · intro g u hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hu)
    exact ⟨_,powers_one,0,Submodule.zero_mem _,fun y => by simp⟩
  · intro g
    exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,fun y => by simp⟩
  · rintro g f k ⟨a,ha,b,hb,h⟩ ⟨c,hc,d,hd,h'⟩
    refine ⟨_,Submodule.add_mem _ ha hc,_,Submodule.add_mem _ hb hd,fun y => ?_⟩
    simp only [Pi.add_apply,h,h']
    ring
  · rintro g t f ⟨a,ha,b,hb,h⟩
    refine ⟨_,Submodule.smul_mem _ t ha,_,Submodule.smul_mem _ t hb,fun y => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,h]
    ring
  intro i g f h
  rw [Cone.op,smul_eq_mul,mul_comm,Pi.add_apply,Cone.weight]
  change Split (g () + (axis () : Degrees Unit) ()) _
  rw [axis,Pi.single_eq_same]
  exact h.prod h₂ (split_coord h₂ i)

end Quad

end
end OctonionRank.RankTwenty.Hilbert
