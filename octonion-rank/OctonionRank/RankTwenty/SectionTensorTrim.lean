module

public import OctonionRank.RankTwenty.SectionTensorFinite

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Numerical
variable {X ρ κ τ : Type*} {B : Cone F Γ X σ}
    {x : X} {g h k : Γ} {P : System B (ρ → F)} {Q : System B E}
    {r : X → ρ → F} {u : X → E} {w : X → ρ → E}

namespace System

theorem pure_mask (S : Set X) (r : X → ρ → F) (u : X → E) :
    pureSec r (act (mask (F := F) S E) u) =
      act (mask (F := F) S (ρ → E)) (pureSec r u) := by
  funext y i
  by_cases hy : y ∈ S
  · simp [pureSec,pureVec,hy]
  simp [pureSec,pureVec,hy]

theorem tensor_trim (P : System B (ρ → F)) (Q : System B E) (S : Set X) :
    (P.tensor Q).trim S = P.tensor (Q.trim S) := by
  refine le_antisymm (range_le.mpr ?_) (tensor_le ?_)
  · intro x g w hw
    let M := (P.tensor (Q.trim S)) x g
    apply tensor_induction (D := fun v => act (mask (F := F) S (ρ → E)) v ∈ M) hw
    · rintro a b rfl r hr u hu
      rw [← pure_mask]
      exact pure_mem hr (trim_mem hu)
    · rw [map_zero]; exact M.zero_mem
    · intro u v hu hv
      rw [map_add]; exact M.add_mem hu hv
    · intro c u hu
      rw [map_smul]; exact M.smul_mem _ hu
    exact fun _ _ hu he => (P.tensor (Q.trim S)).germ hu (act_local _ he)
  intro x g h r hr u hu
  obtain ⟨v,hv,he⟩ := System.mem_range.mp hu
  have hh := trim_mem (S := S) (pure_mem hr hv)
  rw [← pure_mask] at hh
  exact ((P.tensor Q).trim S).germ hh (he.mono fun y hy => congrArg (pureVec (r y)) hy)

theorem tensor_shift (P : System B (ρ → F)) (Q : System B E) (d : Γ) :
    (P.tensor Q).shift d = P.tensor (Q.shift d) := by
  refine le_antisymm ?_ (tensor_le ?_)
  · intro x g w hw
    rw [shift_apply] at hw
    refine tensor_induction (D := fun v => v ∈ P.tensor (Q.shift d) x g) hw ?_
      (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) (fun c _ => Submodule.smul_mem _ c)
      (fun _ _ => System.germ _)
    intro a b he r hr u hu
    rw [show g = a+(b+d) by rw [← add_assoc,he,sub_add_cancel]]
    exact pure_mem hr (mem_shift.mpr hu)
  intro x g h r hr u hu
  rw [shift_apply,add_sub_assoc]
  exact pure_mem hr hu

end System

end
end OctonionRank.RankTwenty.Hilbert
