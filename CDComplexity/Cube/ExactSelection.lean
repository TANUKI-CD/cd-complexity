import CDComplexity.Cube.Semilocal
import CDComplexity.Cube.Selection
import CDComplexity.Cube.SharedRank

/-!
# Two-product selection over semilocal rings (Lemma 7.3 and Corollary 7.4)

We can use the very same vertex potentials as in the scaled construction.
Here the midpoint matrix is a unit, so a single inverse normalizes the products.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Matrix
open scoped Matrix
universe w

variable {R : Type w} [CommRing R] [Finite {M : Ideal R // M.IsMaximal}]
  {I : Type} [Fintype I] [DecidableEq I] {u : ℕ}

namespace Cloud
variable (G : Cloud I u)

theorem two_invertible :
    ∃ (B : Matrix G.A G.A R) (Q : I → Matrix G.B G.A R) (D : I → Matrix G.A G.B R),
      IsUnit B.det ∧ ∀ i j, G.M R i * Q j + D j * (G.M R i)ᵀ = if i=j then B else 0 := by
  obtain ⟨b,hb⟩ := middle_unit R G.A
  exact ⟨Cube.middle b, G.weightedQ b, G.weightedD b, hb, G.two_weighted b⟩

theorem exact_selection : Nonempty (Selection I G.A G.B (1 : R)) := by
  obtain ⟨B,Q,D,hB,h⟩ := G.two_invertible (R := R)
  refine ⟨⟨G.M R, fun j => Q j * B⁻¹, D, fun i => (G.M R i)ᵀ * B⁻¹, ?_⟩⟩
  intro i j
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, h]
  split
  · rw [Matrix.mul_nonsing_inv _ hB, one_smul]
  · rw [Matrix.zero_mul]

end Cloud

/-- Both intermediate index sets may be the same. The constant 64 bounds
their expansion, independently of the logarithmic size constant. -/
theorem selection_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : Type w) [CommRing R] [Finite {M : Ideal R // M.IsMaximal}]
      (I : Type) [Fintype I] [DecidableEq I],
      ∃ (J K : Type) (_ : Fintype J) (_ : Fintype K) (_ : DecidableEq J),
      1 ≤ Fintype.card J ∧ Fintype.card K ≤ 64 * Fintype.card J ∧
      Real.logb 2 (Fintype.card J) ≤ C * (Real.logb 2 (2 * Fintype.card I))^2 *
        Real.logb 2 (Real.logb 2 (4 * Fintype.card I)) ∧
      Nonempty (Selection I J K (1 : R)) := by
  obtain ⟨p,c,_,s⟩ := supply
  refine ⟨16*c+1,by positivity,?_⟩
  intro R _ _ I _ _
  rcases isEmpty_or_nonempty I with hi | hi
  · refine ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,?_,?_,?_,?_⟩
    · simp
    · simp
    · simp
    · exact ⟨⟨0,0,0,0,fun i => isEmptyElim i⟩⟩
  have hr : 1 ≤ Fintype.card I := Fintype.card_pos
  obtain ⟨G,hg⟩ := s _ (bits_pos hr) I (bits_ge _)
  refine ⟨G.A,G.B,inferInstance,inferInstance,inferInstance,G.pos,G.expand,?_,G.exact_selection⟩
  apply le_trans _ (width_log_le hr c)
  have hj := G.pos
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  exact_mod_cast hg

end CDComplexity.Cube
