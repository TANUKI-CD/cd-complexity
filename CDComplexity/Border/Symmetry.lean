import CDComplexity.Border.Moments

/-!
# Equivariance of the moment construction

The ring endomorphism permutes the poles and fixes the evaluation
nodes. The constant projection μ is characterized by its value on the
basis, so no explicit formula for the partial fraction residues is
needed to prove invariance.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Border
variable {A I X : Type*} [CommRing A]

def onValues (σ : A →+* A) (X : Type*) : (X → A) →+* (X → A) where
  toFun f := σ ∘ f
  map_zero' := by funext; simp
  map_one' := by funext; simp
  map_add' _ _ := by funext; simp
  map_mul' _ _ := by funext; simp

theorem onValues_smul (σ : A →+* A) (a : A) (f : X → A) :
    onValues σ X (a • f) = σ a • onValues σ X f := by
  funext x
  exact map_mul σ _ _

theorem onValues_single [DecidableEq X] (σ : A →+* A) (x : X) :
    onValues σ X (Pi.single x 1) = Pi.single x 1 := by
  funext y
  simp [onValues, Pi.single_apply]

namespace Fractions
variable {F : Fractions I A} {σ : A →+* A} {e : Equiv.Perm I}

structure Symmetry (F : Fractions I A) (σ : A →+* A) (e : Equiv.Perm I) : Prop where
  pole : ∀ i, σ (F.a i) = F.a (e i)
  amplitude : ∀ i, σ (F.α i) = F.α (e i)
  nodes : ∀ x, σ (F.v x) = F.v x

namespace Symmetry
variable (h : F.Symmetry σ e)
include h

theorem basic (i : I) : onValues σ (Option I) (F.φ i) = F.φ (e i) := by
  funext x
  change σ (F.φ i x) = _
  rw [φ, map_mul, map_inv_unit σ (F.hva x i), map_sub, h.pole, h.amplitude, h.nodes, φ]

variable [Fintype I] [DecidableEq I]

theorem mean (f : Option I → A) : σ (F.μ f) = F.μ (onValues σ _ f) := by
  obtain ⟨b,rfl⟩ := F.eval_surjective f
  rw [μ_eval, eval_apply]
  simp [map_sum, onValues_smul, h.basic]

theorem weight (x : Option I) : σ (F.μ (Pi.single x 1)) = F.μ (Pi.single x 1) := by
  rw [h.mean, onValues_single]

theorem norm (i : I) : σ (F.ν i) = F.ν (e i) := by
  rw [ν, h.mean, map_mul, h.basic, ν]

theorem dual_map (a b : I → A) (h' : ∀ i, σ (a i) = b (e i)) :
    onValues σ _ (F.dual a) = F.dual b := by
  rw [dual, dual, map_sum]
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [onValues_smul, map_mul, h.basic, map_inv_unit σ (F.ν_unit i), h.norm, h']

variable {W D : I → I → A} {half : A}

theorem motion_map
    (hw : ∀ i j, σ (W i j) = W (e i) (e j))
    (hd : ∀ i j, σ (D i j) = D (e i) (e j))
    (hh : σ half = half) (δ : A) (hδ : σ δ = δ) (i : I) :
    onValues σ _ (F.motion W D half i δ) = F.motion W D half (e i) δ := by
  have hW (j : I) := h.dual_map (W j) (W (e j)) (hw j)
  simp only [motion, map_add, onValues_smul, h.basic, hW, map_pow, hδ, correction]
  congr 1
  exact congrArg (fun f : Option I → A => δ^2 • f) (h.dual_map _ _ (by
    intro j
    rw [map_sub, map_mul, hd, hh, h.mean, map_mul, hW, hW]))

end Symmetry
end Fractions
end CDComplexity.Border
