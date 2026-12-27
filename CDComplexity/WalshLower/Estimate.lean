import CDComplexity.WalshLower.Outputs
import OAI.LinearAlgebra.FiniteFourier.CircuitToFeedback
import OAI.LinearAlgebra.FiniteFourier.BatchedLargeOrders
import OAI.LinearAlgebra.FiniteFourier.RadialPlaneLaws

/-!
# The exact Walsh estimate from spectral geometry

For large groups we apply the robust estimate from [Ope26], setting both
corrections to zero. In binary coordinates the base-two logarithm of the
order is the level. The output count covers the complementary range.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.WalshLower
open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks

variable {F : Type*} [Field F] {k J s : ℕ}

theorem log_order (k : ℕ) : Real.logb 2 ((↑(2^k : ℕ)) : ℝ) = k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num)]

theorem estimate (h2 : (2:F) ≠ 0)
    (P : SpectralPlacementPrices (AlgebraicClosure F) Plane)
    (hP : FourierPlaneLaws P) (hk : 1 ≤ k) (hJ : 1 ≤ J) (hw : ComputesWalsh F k J s) :
    coefficient * J * 2^k * Real.sqrt k ≤ s := by
  rcases le_total (Real.sqrt k) 1000 with hs | hs
  · exact small_order h2 hk hJ hw hs
  have hn : 2 ≤ 2^k := Nat.le_self_pow (by omega) 2
  have hl : 1000 ≤ Real.sqrt (Real.logb 2 (↑(2^k : ℕ))) := by rwa [log_order]
  have ht := batch_realizable h2 hJ hw
  have hρ : 0 < batchRankFraction := by unfold batchRankFraction; positivity
  have hb := large_batch_lower P hP (fun _ : Fin J => block h2 k) hJ hn hl s
    (ht.geometricBorder.jointError (by positivity) (by positivity))
  rw [log_order, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc] at hb
  exact hb

end CDComplexity.WalshLower
