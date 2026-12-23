module

public import OctonionRank.RankTwenty.BladeReverse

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

variable {A D' : Three → Vec 8 F} {l r : Vec 8 F} {S : Space F}

theorem plucker_ne (hi : LinearIndependent F A) : plucker F A ≠ 0 := by
  intro h
  have hm : A 1 ∈ Submodule.span F {A 0} := by
    rw [← wedge_ker (hi.ne_zero 0),LinearMap.mem_ker]
    exact h
  exact hi.notMem_span 1 ((Submodule.span_mono (Set.singleton_subset_iff.mpr
    (show A 0 ∈ A '' {1}ᶜ from ⟨0,by decide,rfl⟩))) hm)

theorem triangle_of_data (n : NullFlag S l r) (ha : BasisOn S A) (hd : BasisOn S D')
    (h₀ : D' 0 = A 0) (h₁ : plucker F D' = plucker F A) (ht : turn l D' = turn l A) :
    Triangular F steps A D' := by
  have hm : D' 1 - A 1 ∈ Submodule.span F {A 0} := by
    rw [← wedge_ker (ha.independent.ne_zero 0),LinearMap.mem_ker,map_sub,sub_eq_zero,← h₀]
    rw [plucker,plucker,← h₀] at h₁
    exact h₁
  apply triangle.mpr
  refine ⟨h₀,hm,(last_iff n ha (hd.mem 2)).mp ?_⟩
  change lastMap l (D' 0) (D' 1) (D' 2) = _ at ht
  rwa [h₀,last_change (n.sing _ (ha.mem _)) hm] at ht

theorem realize (n : NullFlag S l r) (ha : BasisOn S A) (ht : turn l A = r) :
    ∃ t : Flag F, p t = l ∧ q t = r ∧ W t = S ∧ Triangular F steps A (frame t) := by
  let e : Quadric F := ⟨⟨r,n.last.1⟩,n.last.2⟩
  let d : Pair F := ⟨(e,⟨l,n.first.1⟩),mem_prev.mpr n.product⟩
  have he : W₂ d = S := n.space.symm
  let b : Tower.Line F := ⟨(d,⟨A 0,ha.independent.ne_zero _⟩),he.ge (ha.mem 0)⟩
  let t : Flag F := ⟨(b,⟨plucker F A,plucker_ne ha.independent⟩),⟨A 1,he.ge (ha.mem 1),rfl⟩⟩
  have hw : W t = S := he
  obtain ⟨hf,h₀,h₁,h₂⟩ := frame_spec t
  rw [hw] at hf
  exact ⟨t,rfl,rfl,hw,triangle_of_data n ha hf h₀ h₁ (h₂.trans ht.symm)⟩

theorem ext_flag {s t : Flag F} (hp : p s = p t) (hq : q s = q t)
    (hu : frame s 0 = frame t 0) (hv : plucker F (frame s) = plucker F (frame t)) :
    s = t := by
  rw [(frame_spec s).2.1,(frame_spec t).2.1] at hu
  rw [(frame_spec s).2.2.1,(frame_spec t).2.2.1] at hv
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    (Subtype.ext (Subtype.ext hq)) (Subtype.ext hp))) (Subtype.ext hu))) (Subtype.ext hv))

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
