import CDComplexity.WalshLower.Lower
import CDComplexity.Parameters

/-!
# Arithmetic lower bounds for multiplication

The fixed multiplier and the independent pairs use the same constant.
The reduction also permits shared right operands.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki.StraightLine
universe u

/-- The restriction loses two levels. For n ≥ 3 we have n ≤ 3(n−2). -/
def lowerConstant : ℝ := WalshLower.coefficient / (4 * Real.sqrt 3)

theorem lowerConstant_pos : 0 < lowerConstant :=
  transferConstant_pos WalshLower.coefficient_pos

theorem walsh_lower_single : WalshLowerAt.{u} 1 WalshLower.coefficient :=
  fourier_lower.atBatch le_rfl

variable {R : Type u} [CommRing R] {n d m J : ℕ}

/-- Remark 3.4. One odd-characteristic residue field suffices.
Characteristic zero is also allowed. -/
theorem theoremA_over_field (F : Type u) [Field F] [Algebra R F]
    (hF : (2 : F) ≠ 0) (hn : 3 ≤ n) (hJ : 1 ≤ J)
    {P : Program R d m} {I : ProductInputs n J d} (h : ComputesProducts P I) :
    lowerConstant * J * 2^n * Real.sqrt n ≤ P.cost Costs.total :=
  theoremA_of_walsh_algebra (fourier_lower.atBatch hJ) WalshLower.coefficient_pos F hF hn h

variable [Nontrivial R]

/-- Theorem A, allowing arbitrary joint circuits and shared right inputs. -/
theorem theoremA (h2 : IsUnit (2 : R)) (hn : 3 ≤ n) (hJ : 1 ≤ J)
    {P : Program R d m} {I : ProductInputs n J d} (h : ComputesProducts P I) :
    lowerConstant * J * 2^n * Real.sqrt n ≤ P.cost Costs.total :=
  theoremA_of_fourier fourier_lower WalshLower.coefficient_pos h2 hn hJ h

theorem fixed_multiplier_lower (h2 : IsUnit (2 : R)) (hn : 3 ≤ n) {P : Program R (2^n) m}
    (h : ComputesProducts P (fixedOnes n)) :
    lowerConstant * 2^n * Real.sqrt n ≤ P.cost Costs.total :=
  fixed_multiplier_lower_of_walsh walsh_lower_single WalshLower.coefficient_pos h2 hn h

theorem batch_lower (h2 : IsUnit (2 : R)) (hn : 3 ≤ n) (hJ : 1 ≤ J)
    {P : Program R (J * 2^n + J * 2^n) m} (h : ComputesProducts P (independent n J)) :
    lowerConstant * J * 2^n * Real.sqrt n ≤ P.cost Costs.total :=
  batch_lower_of_fourier fourier_lower WalshLower.coefficient_pos h2 hn hJ h

/-- Remark 3.5. The product lower bound holds for arbitrary unit doubling
parameters and permits gates shared by independent pairs. -/
theorem parameter_lower (h2 : IsUnit (2 : R)) (hn : 3 ≤ n) (hJ : 1 ≤ J)
    {μ : ℕ → R} (hu : ∀ k, 1 ≤ k → k ≤ n → IsUnit (μ k))
    {P : Program R (J * 2^n + J * 2^n) m} (h : ComputesParameterized μ n J P) :
    lowerConstant * J * 2^n * Real.sqrt n ≤ P.cost Costs.total :=
  parameter_lower_of_walsh (fourier_lower.atBatch hJ) WalshLower.coefficient_pos h2 hn hu h

end CDComplexity
