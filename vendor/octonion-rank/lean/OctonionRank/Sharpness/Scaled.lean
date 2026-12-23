module

public import OctonionRank.Zorn
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Reindex a scaled sum of unrestricted simple tensors. -/
namespace OctonionRank.Sharpness

variable {F I : Type*} [Field F] [Fintype I]

theorem of_scaled {n : ℕ} (card : Fintype.card I = n)
    (a b c : I → Vec 8 F) {s : F} (hs : s ≠ 0)
    (h : ∀ i j k, ∑ t : I, a t i * b t j * c t k =
      s * (zornTensor : Tensor 8 8 8 F) i j k) :
    tensorRank (zornTensor : Tensor 8 8 8 F) ≤ n := by
  let e := Fintype.equivFinOfCardEq card
  refine tensorRank_le {
    a := fun t => a (e.symm t)
    b := fun t => b (e.symm t)
    c := fun t k => c (e.symm t) k / s
    coefficients := ?_ }
  intro i j k
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply, ← mul_div_assoc, ← Finset.sum_div, h]
  rw [mul_comm s, mul_div_cancel_right₀ _ hs]

end OctonionRank.Sharpness
