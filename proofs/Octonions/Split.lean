module

public import specs.Octonions.Split
public import proofs.Arithmetic.BilinearTensors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Bilinearity and the rank interpretation of the Zorn multiplication tensor. -/

set_option autoImplicit false

public section

namespace MachineProofs.Octonions

universe u
variable {R : Type u} [CommRing R]

/-- The Zorn product is linear in each operand. -/
@[expose]
def splitMultiplyBilinear : (Fin 8 → R) →ₗ[R] (Fin 8 → R) →ₗ[R] (Fin 8 → R) := by
  refine LinearMap.mk₂ R splitMultiply ?_ ?_ ?_ ?_
  · intro x y z
    funext k
    fin_cases k <;> simp [splitMultiply] <;> ring
  · intro r x y
    funext k
    fin_cases k <;> simp [splitMultiply, smul_eq_mul] <;> ring
  · intro x y z
    funext k
    fin_cases k <;> simp [splitMultiply] <;> ring
  · intro r x y
    funext k
    fin_cases k <;> simp [splitMultiply, smul_eq_mul] <;> ring

theorem splitMultiply_bilinear (x y : Fin 8 → R) :
    splitMultiplyBilinear x y = splitMultiply x y := rfl

/-- Rank at most `r` is equivalent to a bilinear formula of length `r`. -/
theorem split_multiplication_tensor_rank_iff (r : ℕ) :
    Arithmetic.bilinearTensorRank (splitMultiplicationTensor R) ≤ r ↔
      Arithmetic.HasBilinearRankAtMost (R := R) (splitMultiply (R := R)) r := by
  simpa only [splitMultiplicationTensor, splitMultiply_bilinear] using
    Arithmetic.Proofs.bilinear_tensor_rank_iff (splitMultiplyBilinear (R := R)) r

end MachineProofs.Octonions
