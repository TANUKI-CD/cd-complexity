module

public import OctonionRank.RankTwenty.SectionTensorTrim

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

namespace Tensor
variable {H : Type*} [AddCommGroup H] [Module F H]
  [Fintype ρ] [DecidableEq ρ] {r₀ : ρ → F} {u₀ : E} {v₀ : ρ → E}

theorem decompose (F : Type*) [Field F] {E : Type*} [AddCommGroup E] [Module F E] (u : ρ → E) :
    ∑ i : ρ, pureVec (Pi.single i (1:F)) (u i) = u := by
  funext j
  simp [Finset.sum_apply,pureVec,Pi.single_apply,ite_smul]

theorem linear_ext {f g : (ρ → E) →ₗ[F] H}
    (he : ∀ r : ρ → F, ∀ u, f (pureVec r u) = g (pureVec r u)) : f = g := by
  apply LinearMap.ext
  intro u
  rw [← decompose F u,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => he _ _

def read (E : Type*) [AddCommGroup E] [Module F E] (l : Module.Dual F (ρ → F)) :
    (ρ → E) →ₗ[F] E :=
  ∑ i : ρ, l (Pi.single i 1) • LinearMap.proj i

theorem read_pure (l : Module.Dual F (ρ → F)) (r : ρ → F) (u : E) :
    read E l (pureVec r u) = l r • u := by
  have he : ∑ i : ρ, r i • (Pi.single i (1:F)) = r := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  have ht := congrArg l he
  rw [map_sum] at ht
  simp only [map_smul,smul_eq_mul] at ht
  rw [read,LinearMap.sum_apply,← ht,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ =>
    (smul_comm (l (Pi.single i 1)) (r i) u).trans (mul_smul _ _ _).symm

theorem read_dual (l : Module.Dual F (ρ → F)) (p : Module.Dual F E) (u : ρ → E) :
    p (read E l u) = l (p ∘ u) := by
  rw [← decompose F u,map_sum,map_sum]
  have h : p ∘ (∑ i : ρ, pureVec (Pi.single i (1:F)) (u i)) =
      ∑ i : ρ, p (u i) • (Pi.single i (1:F)) := by
    rw [decompose]
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  rw [h,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [read_pure,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

def lift (a : (ρ → F) →ₗ[F] (κ → F)) (f : E →ₗ[F] V) : (ρ → E) →ₗ[F] (κ → V) :=
  LinearMap.pi fun j => f.comp (read E ((LinearMap.proj j).comp a))

theorem lift_pure (a : (ρ → F) →ₗ[F] (κ → F)) (f : E →ₗ[F] V) (r : ρ → F) (u : E) :
    lift a f (pureVec r u) = pureVec (a r) (f u) := by
  funext j
  change f (read E ((LinearMap.proj j).comp a) (pureVec r u)) = _
  rw [read_pure,map_smul]
  rfl

theorem pure_total {I : Type*} [Fintype I] {e : I → ρ → F}
    {l : I → Module.Dual F (ρ → F)} (he : ∀ r, ∑ i, l i r • e i = r) (u : ρ → E) :
    ∑ i, pureVec (e i) (read E (l i) u) = u := by
  funext j
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro p
  rw [map_sub,Finset.sum_apply,map_sum,sub_eq_zero]
  have h := congrFun (he (p ∘ u)) j
  rw [Finset.sum_apply] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [pureVec,map_smul,read_dual,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]


end Tensor

end
end OctonionRank.RankTwenty.Hilbert
