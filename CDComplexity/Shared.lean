import CDComplexity.IntegralClifford
import CDComplexity.RankReduction

/-!
# Rank with a shared multiplier (Corollary 6.2)

Multiplication in the extension is used only as a fixed list of linear
maps. The argument works as well for rectangular matrices whose entries
are linear in the shared weights. We use the bit projections in place
of the signs to obtain the same count in every characteristic.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Clifford
open MachineProofs.LoopAlgebras MachineProofs.Arithmetic MachineProofs.Arithmetic.Proofs

variable {d : ℕ} {R X Y W I K : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup W] [Module R W]

/-- The one-factor diagonal for bit projections. -/
def table (a : Fin d → W →ₗ[R] R) (s : Index d) : W →ₗ[R] R :=
  ∑ j, mask R (s j) • a j

def diag (a : Fin d → W →ₗ[R] R) (w : W) (x : Copies X d) : Copies X d :=
  ∑ j, a j w • P R X j x

theorem diag_apply (a : Fin d → W →ₗ[R] R) (w : W) (x : Copies X d) (s : Index d) :
    diag a w x s = table a s w • x s := by
  simp only [diag, Finset.sum_apply, Pi.smul_apply, P_apply, table, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.sum_smul, smul_smul, mul_comm]

theorem rank_diag [Fintype I] (a : Fin d → W →ₗ[R] R) (b : Module.Basis I R X) :
    HasBilinearRankAtMost (R := R) (diag (X := X) a) (Fintype.card I * 2^d) := by
  classical
  rw [← show Fintype.card (I × Index d) = Fintype.card I * 2^d by simp [Index]]
  apply finite_indexed_bilinear_rank (I × Index d) _
    (fun p => table a p.2) (fun p => (b.coord p.1).comp (LinearMap.proj p.2))
    (fun p => Pi.single p.2 (b p.1))
  intro w x
  funext s
  rw [diag_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_apply, Pi.smul_apply]
  have h (i : I) :
      ∑ t : Index d, (table a t w * ((b.coord i).comp (LinearMap.proj t)) x) •
        (Pi.single t (b i) : Copies X d) s = table a s w • b.repr (x s) i • b i := by
    rw [Fintype.sum_eq_single s, Pi.single_eq_same, mul_smul]
    · rfl
    · intro t ht
      rw [Pi.single_eq_of_ne (Ne.symm ht), smul_zero]
  simp only [h, ← Finset.smul_sum, b.sum_repr]

def weighted (a : Fin d → W →ₗ[R] R) (A : Fin d → X →ₗ[R] Y)
    (w : W) (x : Copies X d) : Copies Y d :=
  ∑ j, a j w • lift d (A j) x

theorem weighted_four (a : Fin d → W →ₗ[R] R)
    (A : Fin d → X →ₗ[R] Y) (w : W) (x : Copies X d) :
    weighted a A w x =
      U A (down R X d (diag a w x)) - U A (diag a w (down R X d x)) +
      (down R Y d (diag a w (U A x)) - diag a w (down R Y d (U A x))) := by
  simp only [weighted, four_projections A, diag, map_sum, map_smul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_add (a j w), smul_sub, smul_sub]

/-- Four applications of the diagonal, two at each dimension. -/
theorem rank_weighted [Fintype I] [Fintype K]
    (a : Fin d → W →ₗ[R] R) (A : Fin d → X →ₗ[R] Y)
    (b : Module.Basis I R X) (c : Module.Basis K R Y) :
    HasBilinearRankAtMost (R := R) (weighted a A)
      (2 * (Fintype.card I + Fintype.card K) * 2^d) := by
  have hx := rank_diag a b
  have hy := rank_diag a c
  let idW : W →ₗ[R] W := LinearMap.id
  have h₁ := bilinear_rank_linear_composition _ _ hx idW LinearMap.id
    ((U A).comp (down R X d))
  have h₂ := bilinear_rank_linear_composition _ _ hx idW (down R X d) (-(U A))
  have h₃ := bilinear_rank_linear_composition _ _ hy idW (U A) (down R Y d)
  have h₄ := bilinear_rank_linear_composition _ _ hy idW ((down R Y d).comp (U A))
    (-LinearMap.id)
  have hp := bilinear_rank_addition _ _ _ _ (bilinear_rank_addition _ _ _ _ h₁ h₂)
    (bilinear_rank_addition _ _ _ _ h₃ h₄)
  rw [show 2 * (Fintype.card I + Fintype.card K) * 2^d =
    Fintype.card I * 2^d + Fintype.card I * 2^d +
    (Fintype.card K * 2^d + Fintype.card K * 2^d) by ring]
  convert hp using 1
  funext w x
  rw [weighted_four, sub_eq_add_neg, sub_eq_add_neg]
  rfl

/-- Corollary 6.2 in a specified basis over the base ring. -/
theorem shared_multiplier {E : Type*} [Ring E] [Algebra R E]
    (b : Module.Basis (Fin d) R E) :
    HasBilinearRankAtMost (R := R)
      (fun (c : E) (x : Copies E d) (s : Index d) => c * x s) (4*d*2^d) := by
  let A (j : Fin d) : E →ₗ[R] E := LinearMap.mul R E (b j)
  have h := rank_weighted b.coord A b b
  rw [Fintype.card_fin, show 2 * (d+d) = 4*d by omega] at h
  have e : (fun (c : E) (x : Copies E d) (s : Index d) => c * x s) = weighted b.coord A := by
    funext c x s
    conv_lhs => rw [← b.sum_repr c]
    simp only [weighted, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, smul_mul_assoc,
      Module.Basis.coord_apply]
    rfl
  rw [e]
  exact h

end CDComplexity.Clifford
