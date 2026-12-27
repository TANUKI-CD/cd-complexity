import CDComplexity.Border.Mirrors
import CDComplexity.Border.Real

/-!
# Theorem D

The formal and secant-equation statements are in Border.Multiplication
and Border.Mirrors. This file adds the Euclidean closure bounds and
the rational approximating decompositions for both tensors.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki

theorem cdTensor_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (fun i j o => φ (Tensor.cayleyDickson R n i j o)) = Tensor.cayleyDickson S n := by
  funext i j o
  simp [Tensor.cayleyDickson, apply_ite φ]

theorem omegaTensor_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (fun i j o => φ (omegaTensor R n i j o)) = omegaTensor S n := by
  funext i j o
  simp only [omegaTensor, map_omega, map_single]

theorem theoremD_real (n : ℕ) :
    2^n ≤ realBorderRank (Tensor.cayleyDickson ℝ n) ∧
    realBorderRank (Tensor.cayleyDickson ℝ n) ≤ 3*2^n-1 ∧
    RationalApprox (Tensor.cayleyDickson ℝ n) (3*2^n-1) := by
  have h := (theoremD (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)) n).2
  have ht := (formalRank_le_iff.mp h).rational
  unfold rationalCast at ht
  rw [cdTensor_map] at ht
  exact ⟨(cd_minor ℝ n).real, ht.real, ht⟩

theorem theoremD_mirrors_real (n : ℕ) :
    2^n-1 ≤ realBorderRank (omegaTensor ℝ n) ∧
    realBorderRank (omegaTensor ℝ n) ≤ 37*2^n-3 ∧
    RationalApprox (omegaTensor ℝ n) (37*2^n-3) := by
  have h := (theoremD_mirrors (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)) n).2
  have ht := (formalRank_le_iff.mp h).rational
  unfold rationalCast at ht
  rw [omegaTensor_map] at ht
  exact ⟨(omega_minor ℝ n).real, ht.real, ht⟩

theorem cdRank_lower {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    2^n ≤ cdRank R n := (cd_minor R n).formal.trans (formalRank_le_tensorRank _)

end CDComplexity
