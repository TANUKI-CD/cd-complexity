import CDComplexity.Endpoint.Height
import CDComplexity.Endpoint.Squeeze

/-!
# Two-sided bounds in sufficiently large prime characteristic

The constants and the tower height are uniform. The hypothesis on
the characteristic depends on n, so this gives a finite range of
levels at any fixed prime.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Endpoint

universe u

theorem arithmetic_large_characteristic :
    ∃ (a b : ℝ) (e : ℕ), 0 < a ∧ 0 < b ∧
      ∀ (R : Type u) [CommRing R] [Nontrivial R] (p : ℕ) [CharP R p], p.Prime →
      ∀ n : ℕ, 3 ≤ n → Sharp.tower e (n+2) < p →
        let s := (2:ℝ)^n * Real.sqrt n
        a*s ≤ cdArith R n ∧ (cdArith R n : ℝ) ≤ b*s ∧
        a*s ≤ loopArith R n ∧ (loopArith R n : ℝ) ≤ b*s := by
  obtain ⟨B,e,hB,h⟩ := theoremB_height.{u}
  refine ⟨lowerConstant,2*B,e+1,lowerConstant_pos,by positivity,?_⟩
  intro R _ _ p _ hp n hn hpn
  have hu : UnitsTo R (Sharp.tower e (n+2)) := UnitsTo.of_prime p hp hpn
  obtain ⟨_,hc,hl⟩ := h R n hu
  exact squeeze hu.two hn hB hc hl

end CDComplexity
