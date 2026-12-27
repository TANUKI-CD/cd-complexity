import CDComplexity.LowerReduction
import CDComplexity.WalshLower.Estimate
import OAI.LinearAlgebra.SpectralBooks.EveryField

/-! # The batched Walsh inequality over arbitrary fields with 2 ≠ 0 -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks
universe u

/-- The spectral plane exists over the algebraic closure of the given field.
Its radial limit supplies the two laws used by the large-order estimate. -/
theorem fourier_lower : FourierLowerBound.{u} WalshLower.coefficient := by
  intro F _ h2 k J s hk hJ hw
  obtain ⟨P,hP⟩ := matrix_spectral_plane (AlgebraicClosure F)
  exact WalshLower.estimate h2 (tangentPlane P) (tangentPlane_fourierPlaneLaws P hP) hk hJ hw

end CDComplexity
