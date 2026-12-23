module

public import OctonionRank.RankTwenty.BladeTurn

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ}
  {x z a b c u v w : Vec 8 F} {W : Space F}
  {o : X} {g h' k : Γ} {f : X → F} {p q r : X → Vec 8 F}

variable {t : F} {l : Vec 8 F} {A D : Three → Vec 8 F}

variable {e f₀ : Three → E}

def steps (i : Three) := (i.val : ℤ)

def plane (F : Type*) [Field F] [Module F E] (e : Three → E) :=
  part F e (before steps 2)

theorem plane_le {P : Submodule F E} :
    plane F e ≤ P ↔ e 0 ∈ P ∧ e 1 ∈ P := by
  rw [plane,part_le]
  refine ⟨fun h => ⟨h 0 (by simp [before,steps]),h 1 (by simp [before,steps])⟩,?_⟩
  intro h i hi
  fin_cases i
  · exact h.1
  · exact h.2
  exact absurd hi (by simp [before,steps])

theorem in_plane (F : Type*) [Field F] [Module F E] (e : Three → E) :
    e 0 ∈ plane F e ∧ e 1 ∈ plane F e := plane_le.mp le_rfl

theorem triangle :
    Triangular F steps e f₀ ↔ f₀ 0 = e 0 ∧ f₀ 1 - e 1 ∈ Submodule.span F {e 0} ∧
      f₀ 2 - e 2 ∈ plane F e := by
  have h₀ : part F e (before steps 0) = ⊥ :=
    bot_unique (part_le.mpr fun i hi => False.elim (by fin_cases i <;> exact absurd hi (by simp [before,steps])))
  have h₁ : part F e (before steps 1) = Submodule.span F {e 0} := by
    apply le_antisymm
    · apply part_le.mpr
      intro i hi
      fin_cases i
      · exact Submodule.mem_span_singleton_self _
      all_goals exact absurd hi (by simp [before,steps])
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (part_mem F e (by simp [before,steps]))
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (h₀.le (h 0)),h₁.le (h 1),h 2⟩
  rintro ⟨h,h',h''⟩ i
  fin_cases i
  · change f₀ 0 - e 0 ∈ _; rw [h,sub_self]; exact Submodule.zero_mem _
  · exact h₁.ge h'
  exact h''

theorem triangle_linear (g : E →ₗ[F] V) (h : Triangular F steps e f₀) :
    Triangular F steps (g ∘ e) (g ∘ f₀) := by
  intro i
  have ht : part F e (before steps i) ≤ (part F (g ∘ e) (before steps i)).comap g :=
    part_le.mpr fun j hj => part_mem F (g ∘ e) hj
  simpa only [Submodule.mem_comap,map_sub,Function.comp_apply] using ht (h i)

def lastMap (x a b : Vec 8 F) := (partnerL a).comp ((partnerR b).comp (partnerR (normal x)))

theorem last_apply : lastMap x a b c = blade a b c (normal x) := rfl

theorem last_kills (hs : Singular W) (ha : A 0 ∈ W) (hb : A 1 ∈ W) (x : Vec 8 F) :
    plane F A ≤ (lastMap x (A 0) (A 1)).ker := by
  rw [plane_le,LinearMap.mem_ker,LinearMap.mem_ker,last_apply,last_apply]
  exact ⟨blade_zero₃ hs ha hb,blade_zero₂ (hs _ hb)⟩

theorem last_change (ha : zornNorm a = 0) (hv : v - b ∈ Submodule.span F {a}) :
    lastMap x a v = lastMap x a b := by
  obtain ⟨s,he⟩ := Submodule.mem_span_singleton.mp hv
  apply LinearMap.ext
  intro u
  rw [last_apply,last_apply,blade_apply,blade_apply,sub_eq_iff_eq_add.mp he.symm,
    partner_sum_right,← partnerL_apply (u := partner u (normal x)),map_smul,partnerL_apply,
    ← partnerL_apply,map_add,map_smul,partnerL_apply,nestedL ha,smul_zero,zero_add]
  rfl

end Triality

end
end OctonionRank.RankTwenty.Hilbert
