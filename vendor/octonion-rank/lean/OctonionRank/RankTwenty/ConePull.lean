module

public import OctonionRank.RankTwenty.QuadDomain

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y Δ τ ι κ α : Type*} [AddCommGroup Δ] {B : Cone F Γ X σ} {C : Cone F Δ Y τ}
  {φ : Y → X} {j : σ → τ} {e : Γ →+ Δ}
  {g : Γ} {y : Y} {f : X → F} {u : X → E}

namespace Cone

def GradedMap (B : Cone F Γ X σ) (C : Cone F Δ Y τ) (φ : Y → X) (e : Γ →+ Δ) :=
  ∀ i, B.coord i ∘ φ ∈ C.forms (e (B.deg i))

def RegularAt (B : Cone F Γ X σ) (C : Cone F Δ Y τ) (φ : Y → X) (e : Γ →+ Δ) (y : Y) :=
  ∀ i, Reg C y (e (B.deg i)) (B.coord i ∘ φ)

theorem GradedMap.form (h : GradedMap B C φ e) (hf : f ∈ B.forms g) :
    f ∘ φ ∈ C.forms (e g) := by
  refine generated_induction (P := fun g f => f ∘ φ ∈ C.forms (e g)) hf ?_
    (fun _ => Submodule.zero_mem _) (fun _ _ _ a b => Submodule.add_mem _ a b)
    (fun _ r _ a => Submodule.smul_mem _ r a) ?_
  · intro a v hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hv)
    rw [map_zero]
    exact C.one
  intro i b v hv
  rw [op,smul_eq_mul,mul_comm,weight,map_add]
  exact Cone.mul hv (h i)

theorem GradedMap.regular (h : GradedMap B C φ e) (y : Y) : RegularAt B C φ e y :=
  fun i => reg_form (h i)

namespace RegularAt
variable (h : RegularAt B C φ e y)
include h

theorem form (hf : f ∈ B.forms g) : Reg C y (e g) (f ∘ φ) := by
  refine generated_induction (P := fun g f => Reg C y (e g) (f ∘ φ)) hf ?_
    (fun _ => reg_zero) (fun _ _ _ a b => a.add b) (fun _ r _ a => a.scale r) ?_
  · intro a v hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hv)
    rw [map_zero]
    exact reg_one
  intro i b v hv
  rw [op,smul_eq_mul,mul_comm,weight,map_add]
  exact hv.mul (h i)

theorem tendsto : Tendsto φ (C.near y) (B.near (φ y)) := by
  intro S hs
  obtain ⟨g,f,hf,hn,he⟩ := hs
  exact ((h.form hf).nonzero hn).mono fun _ hu => he _ hu

theorem reg (hf : Reg B (φ y) g f) : Reg C y (e g) (f ∘ φ) := by
  obtain ⟨k,p,hp,hn,hf⟩ := hf
  have ht := ((h.form hp).inv hn).mul (h.form hf)
  rw [map_add,show -e k + (e g + e k) = e g by abel] at ht
  apply ht.congr
  filter_upwards [(h.form hp).nonzero hn] with t he
  change (p (φ t))⁻¹ * (p (φ t) * f (φ t)) = _
  exact inv_mul_cancel_left₀ he _

theorem vector (hu : RegV B (φ y) g u) : RegV C y (e g) (u ∘ φ) := fun l => h.reg (hu l)

end RegularAt
end Cone

end
end OctonionRank.RankTwenty.Hilbert
