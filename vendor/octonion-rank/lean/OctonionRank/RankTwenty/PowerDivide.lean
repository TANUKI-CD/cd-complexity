module

public import OctonionRank.RankTwenty.PowerPath

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {f k : E → F} {n m : ℤ} {l : Module.Dual F E} {a : E}
  {X ι α : Type*} {B : Cone F Γ X σ} {g : Γ} {p : X → F}

/-- Restriction to a hyperplane and division by its equation, valid
for all integer degrees, including the lower endpoint. -/
def projectOff (l : Module.Dual F E) (a : E) := LinearMap.id - l.smulRight a

theorem projectOff_apply (l : Module.Dual F E) (a u : E) : projectOff l a u = u - l u • a := rfl

theorem powers_difference (hf : f ∈ powers F E n) (l : Module.Dual F E) (a : E) :
    ∃ g ∈ powers F E (n-1), ∀ u, f u - f (projectOff l a u) = g u * l u := by
  let P := projectOff l a
  refine powers_induction (P := fun n f => ∃ g ∈ powers F E (n-1),
    ∀ u, f u - f (P u) = g u * l u) hf ?_ ?_ ?_ ?_ ?_
  · exact ⟨0,Submodule.zero_mem _,fun u => by simp⟩
  · exact fun n => ⟨0,Submodule.zero_mem _,fun u => by simp⟩
  · rintro n f k ⟨g,hg,he⟩ ⟨h,hh,ht⟩
    refine ⟨_,Submodule.add_mem _ hg hh,fun u => ?_⟩
    simp only [Pi.add_apply,add_mul,← he,← ht]
    ring
  · rintro n r f ⟨g,hg,he⟩
    refine ⟨_,Submodule.smul_mem _ r hg,fun u => ?_⟩
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,he,Pi.smul_apply,smul_mul_assoc]
  rintro m n f hf ⟨g,hg,he⟩
  have h₁ := powers_mul hg (powers_linear m)
  rw [sub_add_cancel] at h₁
  rw [add_sub_cancel_right]
  refine ⟨_,Submodule.add_mem _ h₁ (Submodule.smul_mem _ (m a) (powers_pull hf P)),fun u => ?_⟩
  have hm : m (P u) = m u - l u * m a := by
    rw [show P = projectOff l a from rfl,projectOff_apply,map_sub,map_smul,smul_eq_mul]
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,hm]
  linear_combination m u * he u

theorem powers_divide (hf : f ∈ powers F E n) (ha : l a = 1)
    (hz : ∀ u, l u = 0 → f u = 0) : ∃ g ∈ powers F E (n-1), f = g * (⇑l) := by
  obtain ⟨g,hg,he⟩ := powers_difference hf l a
  refine ⟨_,hg,funext fun u => ?_⟩
  have ht : l (projectOff l a u) = 0 := by
    rw [projectOff_apply,map_sub,map_smul,smul_eq_mul,ha,mul_one,sub_self]
  have h := he u
  rwa [hz _ ht,sub_zero] at h

def powersMap (n : ℤ) (e : V →ₗ[F] E) : powers F E n →ₗ[F] powers F V n where
  toFun f := ⟨f.1 ∘ e,powers_pull f.2 e⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def powersTimes (n : ℤ) (l : Module.Dual F E) : powers F E (n-1) →ₗ[F] powers F E n where
  toFun f := ⟨f.1 * ⇑l,by simpa only [sub_add_cancel] using powers_mul f.2 (powers_linear l)⟩
  map_add' f g := by ext u; simp [add_mul]
  map_smul' r f := by ext u; simp [mul_assoc]

theorem powersTimes_injective [Infinite F] (ha : l a ≠ 0) (n : ℤ) :
    Function.Injective (powersTimes n l) := by
  intro f k h
  apply Subtype.ext
  refine powers_eq f.2 k.2 l ha fun b hb => mul_right_cancel₀ hb ?_
  exact congrFun (congrArg Subtype.val h) b

end
end OctonionRank.RankTwenty.Hilbert
